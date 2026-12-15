import Examples
import Audit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Jihoo Jihoo.Tm

private def verdict (goal candidate : Tm) :=
  (check goal candidate).map Subtype.val

private def result (goal candidate : Tm) :=
  (evaluate goal candidate).map Subtype.val

-- For every A in U₂ and x in A, return x.
private def idType := pi (univ 2) (pi (var 0) (var 1))
private def identity := lam (univ 2) (lam (var 0) (var 0))

example : verdict idType identity = .ok 3 := by cbv
example : HasType [] identity idType := (check_sound (by decide)).2
example : result (univ 1) (app (app identity (univ 1)) (univ 0)) = .ok (univ 0) := by cbv

-- The second field has the type stored in the first.
private def packageType := sigma (univ 2) (var 0)
private def package := pair (univ 1) (univ 0) (var 0)
private def unpack := lam packageType (snd (var 0))

example : verdict packageType package = .ok 3 := by cbv
example : verdict (pi packageType (fst (var 0))) unpack = .ok 3 := by cbv
example : result (univ 1) (app unpack package) = .ok (univ 0) := by cbv
example : result (univ 2) (fst package) = .ok (univ 1) := by cbv
example : verdict (univ 1) (snd package) = .ok 2 := by cbv

-- The free variable in the argument stays free under a new binder.
example : (lam (var 0) (var 1)).inst (var 0) = lam (var 0) (var 1) := by cbv
example : (pair (var 0) (var 1) (var 1)).inst (var 2) =
    pair (var 2) (var 0) (var 3) := by cbv

-- Expose computed heads in function, pair and universe positions.
private def aliasOf (i : Nat) (a : Tm) := app (lam (univ i) (var 0)) a
example : verdict (pi (aliasOf 3 idType) (pi (univ 1) (univ 1)))
    (lam (aliasOf 3 idType) (app (var 0) (univ 1))) = .ok 3 := by cbv
example : verdict (pi (aliasOf 3 packageType) (univ 2))
    (lam (aliasOf 3 packageType) (fst (var 0))) = .ok 3 := by cbv
example : verdict (pi (aliasOf 2 (univ 1)) (univ 1))
    (lam (aliasOf 2 (univ 1)) (var 0)) = .ok 2 := by cbv
example : verdict (pi (univ 2) (aliasOf 2 (var 0)))
    (lam (univ 2) (univ 0)) = .error .mismatch := by cbv

-- Check both inputs, including annotations and discarded components.
example : verdict (univ 0) (univ 0) = .error .mismatch := by cbv
example : verdict (univ 2) (univ 0) = .error .mismatch := by cbv
example : verdict (var 0) (var 0) = .error (.unbound 0) := by cbv
example : verdict identity identity = .error .expectedType := by cbv
example : verdict idType (lam (univ 2) (lam (var 0) (var 2))) =
    .error (.unbound 2) := by cbv
example : verdict idType (lam (univ 2) (lam (var 0) (var 1))) = .error .mismatch := by cbv
example : verdict (univ 1) (app (univ 0) (univ 0)) = .error .expectedFunction := by cbv
example : verdict (univ 1) (snd identity) = .error .expectedPair := by cbv
example : verdict (univ 1) (app (lam (univ 1) (univ 0)) (univ 1)) = .error .mismatch := by cbv
example : result (univ 1) (fst (pair (univ 0) (univ 0) (var 0))) = .error .mismatch := by cbv
example : verdict packageType (pair (univ 1) (univ 0) (var 1)) = .error (.unbound 1) := by cbv

-- An untyped self-application has no normal form. Inference must
-- reject it before any attempt to normalize a goal or a candidate.
private def selfApply := lam (univ 0) (app (var 0) (var 0))
private def loopTerm := app selfApply selfApply
example : verdict loopTerm (univ 0) = .error .expectedFunction := by cbv
example : result (univ 1) loopTerm = .error .expectedFunction := by cbv

-- Normalize under a binder and check that the annotation is reduced too.
example : result (pi (univ 1) (univ 1))
    (lam (aliasOf 2 (univ 1)) (app (lam (univ 1) (var 0)) (var 0))) =
    .ok (lam (univ 1) (var 0)) := by cbv

-- Polarity, order, absorption and simultaneous dimension substitution.
section
private def i := Dim.var 0
private def j := Dim.var 1
private def k := Dim.var 1000000
example : i.meet i.rev != Dim.zero := by cbv
example : i.join i.rev != Dim.one := by cbv
example : (i.meet j).join (i.meet j.rev) != i := by cbv
example : (j.meet i).join i = i := by cbv
example : (i.join j).rev = j.rev.meet i.rev := by cbv
example : k.meet (j.join i) = (i.meet k).join (k.meet j) := by cbv
example : (i.join j.rev).subst (Dim.cons k Dim.var) = k.join i.rev := by cbv
example : ((i.join j).meet i.rev).subst (Dim.single Dim.zero) = i := by cbv
end

section
open Jihoo.Examples
private def constantType := dlam (univ 1)
private def constantSection := dlam (univ 0)

example : result (line (univ 1)) (app (app reverse constantType) constantSection) =
    .ok constantSection := by cbv
example : result sampleType (dapp sweep Dim.zero) = .ok (sample Dim.zero) := by cbv
example : result sampleType (dapp sweep Dim.one) = .ok (sample Dim.one) := by cbv
example : verdict (line (univ 0)) constantSection = .error .mismatch := by cbv
example : verdict (line (univ 0)) (dlam (var 0)) = .error (.unbound 0) := by cbv
example : verdict (univ 1) (dapp identity i) = .error .expectedLine := by cbv
example : verdict (univ 1) (app constantSection (univ 0)) = .error .expectedFunction := by cbv

-- An input can be returned at a convertible coordinate. Merely
-- agreeing at every endpoint is insufficient for conversion.
#guard (check (transportType 2 i (i.meet (i.join j))) (stay 2 i)).isOk
#guard !(check (transportType 2 Dim.zero (i.meet i.rev)) (stay 2 Dim.zero)).isOk
#guard (checkPath (univ 1) (movingType Dim.zero) (movingType Dim.one)
  (dlam (movingType i))).isOk
#guard (check (movingType Dim.zero) (stay 0 Dim.zero)).isOk
#guard !(check (movingType Dim.one) (stay 0 Dim.zero)).isOk
#guard (check (returningType.dinst Dim.zero) (stay 0 Dim.zero)).isOk
#guard (check (returningType.dinst Dim.one) (stay 0 Dim.zero)).isOk
#guard (checkLift returningType).problem == some .mismatch
#guard (checkLift (movingType i)).problem == some .mismatch
#guard (checkLift (movingType j)).isOk
#guard (checkLift hiddenBit).isOk
#guard (checkLift (var 0)).problem == some (.unbound 0)
#guard (checkLift yes).problem == some .expectedType

-- The direction of the domain family matters.
example : verdict (pi types (pi (sectionOf (var 0)) (sectionOf (var 1)))) reverse =
    .error .mismatch := by cbv
-- An ambient dimension moves past a new dimension binder. Ordinary
-- variables only move under ordinary binders.
example : (dlam (dapp (var 0) i)).inst (dapp (var 0) i) =
    dlam (dapp (dapp (var 0) j) i) := by cbv
example : (dlam (dapp (var 0) (i.meet j))).dinst i.rev =
    dlam (dapp (var 0) (i.meet j.rev)) := by cbv
example : verdict (pi (aliasOf 3 (line (univ 2))) (univ 2))
    (lam (aliasOf 3 (line (univ 2))) (dapp (var 0) i)) = .ok 3 := by cbv
example : sweep.dimensions = 0 := by cbv
example : (sample j).dimensions = 2 := by cbv
end

section
open Jihoo.Examples

private def start := sample Dim.zero
private def finish := sample Dim.one
#guard (checkPath sampleType start finish sweep).isOk
#guard (checkPath sampleType finish start (sweep.reparam i.rev)).isOk
#guard (checkPath sampleType start start sweep).problem ==
    some (.endpoint true (.different start finish))
#guard (checkPath sampleType finish finish sweep).problem ==
    some (.endpoint false (.different finish start))
#guard (checkPath sampleType start finish (var 0)).problem ==
    some (.line (.unbound 0))
-- This endpoint reduces to start but its argument has the wrong universe.
#guard (checkPath sampleType (app (lam (univ 1) start) (univ 1)) finish sweep).problem ==
    some (.endpoint false (.invalid .mismatch))
-- Distinct interiors can have the same endpoints.
#guard (checkPath sampleType start start (sweep.reparam (i.meet i.rev))).isOk
#guard (checkPath sampleType start start start.constant).isOk
#guard (checkPath sampleType start finish start.constant).isOk == false

-- Open the context of reverse_section. A : I → U₂ and p : (i : I) → A i.
private def ctx := [sectionOf (var 0), types]
private theorem ctxOk : WellFormed ctx := by
  have h : HasType [] types (univ 3) := (check_iff _ _).mp (by cbv)
  have wf : WellFormed [types] := .cons .nil h
  exact wf.cons ((checkIn_iff wf (univ 2) _).mp (by cbv))

#guard !(checkLiftIn ctxOk (dapp (var 1) i)).isOk
#guard (checkLiftIn ctxOk (dapp (var 1) j)).isOk
#guard (checkPathIn ctxOk (dapp (var 1) i) (dapp (var 0) Dim.zero)
    (dapp (var 0) Dim.one) (var 0)).isOk
#guard (checkPathIn ctxOk (dapp (var 1) i) (dapp (var 0) Dim.one)
    (dapp (var 0) Dim.one) (var 0)).problem == some (.endpoint false (.invalid .mismatch))
#guard (fillLineIn ctxOk (dapp (var 1) i) (var 0) (walls bentCoord)).isOk
#guard !(fillLineIn ctxOk (dapp (var 1) i) (var 1) (walls bentCoord)).isOk
-- An endpoint has the required dependent type only on its own face.
#guard (checkBoundaryIn ctxOk (dapp (var 1) i) [⟨i.rev, dapp (var 0) Dim.zero⟩,
    ⟨i, dapp (var 0) Dim.one⟩]).isOk
#guard !(checkBoundaryIn ctxOk (dapp (var 1) i) [⟨i, dapp (var 0) Dim.zero⟩]).isOk
end

section
open Jihoo.Examples
-- Compose two perpendicular observations of a square. The inferred
-- top edge varies both coordinates even though each input varies one.
#guard around.toOption.map (fun f => f.val == diagonalSquare) == some true
#guard around.toOption.map (fun f => f.val.top == diagonal) == some true
#guard (checkPath observeType (observe Dim.zero Dim.zero) (observe Dim.one Dim.one) diagonal).isOk
#guard (composePaths sampleType start finish start sweep (sweep.reparam i.rev)).toOption.map
  (fun f => f.val.top == start.constant) == some true

private def firstFailure := composePaths sampleType start start finish sweep sweep
private def secondFailure := composePaths sampleType start finish finish sweep sweep
#guard match firstFailure with | .error (.first _) => true | _ => false
#guard match secondFailure with | .error (.second _) => true | _ => false

-- The square candidate has to meet all three edges. A constant square
-- happens to have the correct outer endpoints in the round trip.
#guard !(checkCube sampleType start (horn start sweep (sweep.reparam i.rev))).isOk

-- Compose in an ordinary open context, with the input line unknown.
private theorem lineCtx : WellFormed [line bit] :=
  .cons .nil (a := line bit) (i := 1) ((check_iff _ _).mp (by cbv))
#guard (composeIn lineCtx bit (dapp (var 0) Dim.zero) (dapp (var 0) Dim.one)
  (dapp (var 0) Dim.zero) (var 0) ((var 0).reparam i.rev)).isOk

-- A dimension binder inside an endpoint must stay distinct from the
-- two new coordinates of the composition square.
private def nested (r : Dim) := dlam (observe (r.wk) (Dim.var 0))
private def nestedPath := dlam (nested i)
#guard (composePaths (line observeType) (nested Dim.zero) (nested Dim.one)
    (nested Dim.zero) nestedPath (nestedPath.reparam i.rev)).toOption.map
      (fun f => f.val.top == (nested Dim.zero).constant) == some true

-- Validate partial elements before committing to an interior.
#guard (checkBoundary sampleType edges).isOk
#guard (checkBoundary sampleType bent).isOk
#guard (checkBoundary bit opposite).isOk
#guard !(Word.fill opposite).isOk
#guard (Word.fill [⟨i.rev, app flip no⟩, ⟨i, yes⟩]).toOption.map Subtype.val == some true
#guard (Word.fill [⟨i, no⟩, ⟨i.meet i.rev, var 0⟩]).toOption.map Subtype.val == some false
#guard (Word.fill []).isOk
#guard !(Word.fill [⟨Dim.one, app (lam (univ 1) no) (univ 1)⟩]).isOk
#guard (checkBoundary bit []).isOk
#guard (checkBoundary (var 0) []).problem == some (.goal (.unbound 0))
#guard (checkBoundary bit [⟨i.meet i.rev, var 0⟩]).isOk
#guard (checkBoundary bit [⟨i, var 0⟩]).problem == some (.side 0 [⟨0,false⟩] (.unbound 0))
#guard (checkBoundary bit [⟨i.join j, app flip no⟩, ⟨j, yes⟩]).isOk
#guard (checkBoundary sampleType [⟨j.rev, start⟩, ⟨j, sample i⟩, ⟨i.meet j, start⟩]).problem ==
    some (.overlap 1 2 [⟨1,false⟩,⟨0,false⟩] (.different start finish))
-- The disagreement disappears at both corners of the intersection.
#guard (checkBoundary sampleType [⟨i, sample (k.meet k.rev)⟩, ⟨j, start⟩]).problem ==
    some (.overlap 0 1 [⟨0,false⟩,⟨1,false⟩] (.different start (sample (k.meet k.rev))))
#guard !(checkBoundary sampleType [⟨j, start⟩, ⟨i, sample (k.meet k.rev)⟩]).isOk

-- Solve the whole boundary of a line, including a nonconstant left edge.
#guard (fillLine sampleType sweep (walls Dim.zero)).toOption.map Subtype.val == some (i.meet j)
#guard (fillLine sampleType sweep (walls bentCoord)).isOk
#guard (checkCube sampleType (inferredTile bentCoord) bent).isOk
#guard !(checkCube sampleType (inferredTile bentCoord) edges).isOk
#guard !(fillLine sampleType sweep (walls Dim.one)).isOk
#guard !(Dim.solve [⟨i, j.meet j.rev⟩, ⟨i, Dim.zero⟩]).isSome
#guard (Dim.solve [⟨i.join j, i.meet j⟩, ⟨i, j⟩, ⟨j, i⟩]).isSome
#guard (Dim.solve [⟨i.meet i.rev, Dim.one⟩]).map Subtype.val == some Dim.zero
#guard (Dim.solve [⟨Dim.one, k.rev⟩]).map Subtype.val == some k.rev
#guard (Dim.solve [⟨i, j⟩, ⟨i.rev, k⟩]).isSome
#guard (Dim.solve []).map Subtype.val == some Dim.zero
#guard !(fillLine sampleType (var 0) []).isOk

-- The two corner restrictions of the bent edge agree with the boundary.
example : bentEdge.dsub (Dim.cons i (Dim.single Dim.zero)) = sample Dim.zero := by cbv
example : bentEdge.dsub (Dim.cons i (Dim.single Dim.one)) = sample Dim.zero := by cbv
#guard (checkCube sampleType tile edges).isOk
#guard (checkCube sampleType tile bent).problem ==
  some (.side 0 [⟨0, true⟩] (.different bentEdge (sample Dim.zero)))
#guard !(checkCube sampleType tile (square start (sample j) start (sample j))).isOk
#guard (checkCube sampleType tile [⟨i.rev.join j.rev, start⟩]).isOk
#guard (checkCube sampleType tile [⟨i.meet j, finish⟩]).isOk
#guard !(checkCube sampleType tile [⟨i.join j, finish⟩]).isOk
#guard !(checkCube sampleType tile [⟨i.meet j, var 0⟩]).isOk
-- An impossible condition asks for no values. The interior is always checked.
#guard (i.meet i.rev).faces.isEmpty
#guard (i.join i.rev).faces.length == 2
#guard (checkCube sampleType tile [⟨i.meet i.rev, var 0⟩]).isOk
#guard (checkCube sampleType (var 0) [⟨i.meet i.rev, start⟩]).problem ==
    some (.interior (.unbound 0))
-- No vertices are singled out by a total face.
#guard Dim.one.faces == [[]]
#guard (checkCube sampleType tile [⟨Dim.one, sample (j.meet i)⟩]).isOk
#guard !(checkCube sampleType tile [⟨Dim.one, start⟩]).isOk
-- A three-dimensional example. The remaining coordinates stay generic.
#guard (checkCube sampleType (sample ((i.meet j).join k))
  [⟨i.rev, sample k⟩, ⟨j.rev, sample k⟩, ⟨k.rev, tile⟩, ⟨k, finish⟩,
   ⟨i, sample (j.join k)⟩, ⟨j, sample (i.join k)⟩]).isOk
end

section
open Jihoo.Examples
-- The source observations disagree by conversion, but their erased
-- implementations and execution results coincide.
example : start.erase = finish.erase := sweep_path.same_code rfl rfl
example : execute sampleType start = execute sampleType finish := sweep_path.execute_eq
#guard (execute sampleType start).toOption == some (.lam (.var 0))
#guard (execute sampleType finish).toOption == some (.lam (.var 0))
#guard (execute (line sampleType) sweep).toOption == some (.lam (.var 0))
#guard (execute sampleType tile).toOption == some (.lam (.var 0))
#guard (execute bit (app flip no)).toOption == some yes.erase
#guard (execute (univ 1) (app unpack package)).toOption == some Run.unit
#guard (execute (univ 1) loopTerm).isOk == false
#guard (execute (univ 1) (fst (pair (univ 0) (univ 0) (var 0)))).isOk == false
end

section
open Jihoo.Examples Jihoo.Word

private def compiledMask (t : Tm) := (Word.compile t).toOption.map Gate.mask
#guard (checkPath ternary.dwk (selectAt Dim.zero) (selectAt Dim.one) (chooseUsing.ap sweep)).isOk
#guard compiledMask (selectAt Dim.zero) == some 0xca#8
#guard compiledMask (selectAt Dim.one) == some 0xca#8
#guard compiledMask majority == some 0xe8#8
#guard compiledMask parity == some 0x96#8
#guard !(Word.compile yes).isOk
#guard !(Word.compile (app (lam (univ 1) parity) (univ 1))).isOk

private def operations : Gate → Nat
  | .and a b | .or a b | .xor a b => operations a + operations b + 1
  | _ => 0

-- The inner substitution pass sees applications exposed by an outer
-- beta step. Every link in this chain collapses in the same traversal.
private def nestedNegations := (512 : Nat).repeat (fun x => app flip x) yes
#guard nestedNegations.fuse == yes
#guard nestedNegations.erase.fuse == yes.erase
#guard (check (equal nestedNegations yes) (reflexivity yes)).isOk
#guard !(check (equal nestedNegations no) (reflexivity yes)).isOk
#guard (execute bit nestedNegations).toOption == some yes.erase

-- A redex in a directly applied body gets the full outer traversal.
private def wrappedNegations := app (lam bit nestedNegations) no
#guard wrappedNegations.fuse == yes
#guard wrappedNegations.erase.fuse == yes.erase

-- Dropped arguments and fields remain subject to the original checks.
private def ignoreBit := lam bit yes
private def duplicate := lam bit (pair (var 0) (var 0) bit)
#guard (app duplicate nestedNegations).fuse == pair yes yes bit
#guard (app duplicate nestedNegations).erase.fuse == (pair yes yes bit).erase
#guard (execute bit (app ignoreBit nestedNegations)).toOption == some yes.erase
#guard !(execute bit (app ignoreBit (univ 0))).isOk
#guard (execute bit (snd (pair nestedNegations no bit))).toOption == some no.erase
#guard (execute bit (fst (pair no nestedNegations bit))).toOption == some no.erase
#guard !(execute bit (fst (pair no (univ 1) bit))).isOk
#guard !(execute bit (snd (pair (var 0) no bit))).isOk

-- Reduction must also handle open binders, projections and newly
-- exposed interval applications, including dimension weakening.
#guard (app (lam (line bit) (dlam (dapp (var 0) j))) (dlam (dapp (var 0) i))).fuse ==
    dlam (dapp (var 0) j)
#guard (app (lam (line bit) (dlam (var 0))) (dapp (var 0) i)).fuse ==
    dlam (dapp (var 0) j)
#guard (app (lam packageType (snd (var 0))) package).fuse == univ 0

-- All three-input functions, including the constants and projections.
#guard (List.range 256).all fun n =>
  match Word.compile (fromTable n) with
  | .ok g => g.mask.toNat == n && operations g ≤ 7
  | .error _ => false
end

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

#guard (Code.ofType (aliasOf 1 bit)).toOption == some bitCode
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

#guard triples.values.length == 8
#guard !(Route.verify triples triples rotate rotate).isOk
#guard (rotation.map Circuit.compile).toOption == some ⟨.y,.z,.x⟩
#guard (controlledFlip.map Circuit.compile).toOption == some ⟨.x,.y,.xor .z (.and .x .y)⟩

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

-- Audit the transitive dependencies of the executable and its metatheory.
open Lean in
run_cmd do
  let roots ← IO.ofExcept (proofRoots (← getEnv))
  for name in roots do
    for ax in ← collectAxioms name do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError m!"{name} depends on unexpected axiom {ax}"
