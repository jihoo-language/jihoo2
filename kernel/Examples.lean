import Word
import Word.Higher
import Examples.Kan
import Examples.Routes
import Examples.Reversible
import Examples.PathExpr
import Examples.Higher

/-! Objects built from the core alone. Each declaration below is ordinary
    Lean data. Only the explicit calls to the checker certify these terms. -/
namespace Jihoo.Examples
open Tm

export Word (bit yes no flip)

-- Leibniz equality. A proof transports evidence for every predicate
-- on bits from the left endpoint to the right endpoint.
def predicate := pi bit (univ 1)

def equal (x y : Tm) :=
  pi predicate (pi (app (var 0) x.wk) (app (var 1) y.wk.wk))

def reflexivity (x : Tm) :=
  lam predicate (lam (app (var 0) x.wk) (var 0))

-- ∀ x y z, x = y → y = z → x = z
def transitivity :=
  pi bit (pi bit (pi bit (pi (equal (var 2) (var 1))
    (pi (equal (var 2) (var 1)) (equal (var 4) (var 2))))))

-- λ x y z xy yz P h. yz P (xy P h)
def compose :=
  lam bit (lam bit (lam bit (lam (equal (var 2) (var 1))
    (lam (equal (var 2) (var 1)) (lam predicate (lam (app (var 0) (var 5))
      (app (app (var 2) (var 1)) (app (app (var 3) (var 1)) (var 0)))))))))

theorem flip_no : HasType [] (reflexivity yes) (equal (app flip no) yes) :=
  (check_iff _ _).mp (by cbv)

theorem transitive : HasType [] compose transitivity :=
  (check_iff _ _).mp (by cbv)

example : (evaluate bit (app flip no)).map Subtype.val = .ok yes := by cbv
example : (check (equal (app flip no) no) (reflexivity yes)).isOk = false := by cbv

-- Given A : I → U₂ and p : (i : I) → A i, turn p around.
-- Its result is a section of i ↦ A (~i), even for an unknown A.
def types := line (univ 2)
def sectionOf (a : Tm) := line (dapp a.dwk (.var 0))
def reverseType :=
  pi types (pi (sectionOf (var 0)) (line (dapp (var 1) (Dim.var 0).rev)))
def reverse :=
  lam types (lam (sectionOf (var 0)) (dlam (dapp (var 0) (Dim.var 0).rev)))

theorem reverse_section : HasType [] reverse reverseType :=
  (check_iff _ _).mp (by cbv)

-- At coordinate r this type asks for a function F 0 → F r for every
-- type line F. It has an inhabitant at zero and none at one.
def movingType (r : Dim) := transportType 0 Dim.zero r

theorem moving_path :
    HasPath [] (univ 1) (movingType Dim.zero) (movingType Dim.one)
      (dlam (movingType (Dim.var 0))) := by
  have atDim (r : Dim) : Conv (dapp (dlam (movingType (Dim.var 0))) r) (movingType r) := by
    apply (Par.dbeta (.refl _)).steps.conv.trans
    simp [movingType, transportType, dinst, dsub, Dim.single, Dim.cons, Dim.zero]
    exact .refl _
  exact ⟨.dlam (transportType_typed _ _ _), ⟨transportType_typed _ _ _, atDim _⟩,
    ⟨transportType_typed _ _ _, atDim _⟩⟩

theorem moving_start : HasType [] (stay 0 Dim.zero) (movingType Dim.zero) :=
  stay_typed 0 Dim.zero

theorem moving_end (t : Tm) : ¬ HasType [] t (movingType Dim.one) := by
  intro h
  cases (transport_iff 0 Dim.zero Dim.one).mp ⟨t, h⟩

-- Bend the family back to zero. The same input fits at both ends,
-- but no section can reach the generic interior.
def returningType := movingType ((Dim.var 0).meet (Dim.var 0).rev)

theorem returning_ends :
    returningType.dinst Dim.zero = movingType Dim.zero ∧
    returningType.dinst Dim.one = movingType Dim.zero := by constructor <;> cbv

theorem returning_empty (p : Tm) : ¬ HasType [] p (line returningType) := by
  intro h
  exact (Dim.interior 0).1 ((transport_iff 0 _ _).mp ⟨_, h.generic⟩).symm

-- A computed constant family admits a strict lift for every input.
def hiddenBit := dapp (dlam bit) (Dim.var 0)

theorem hidden_path : HasPath [] hiddenBit yes yes yes.constant := by
  have ok := (checkLift_iff hiddenBit).mp (by cbv)
  exact ok.path .nil ((check_iff _ _).mp (by cbv))

-- Evaluating at a variable coordinate gives a nonconstant line of
-- functions. Its ends evaluate an arbitrary input at opposite ends.
def sampleType := pi (line bit) bit
def sample (r : Dim) := lam (line bit) (dapp (var 0) r)
def sweep := dlam (sample (.var 0))

theorem sample_at (r : Dim) :
    (evaluate sampleType (dapp sweep r)).map Subtype.val = .ok (sample r) := by
  have h : HasType [] sweep (.line sampleType) := (check_iff _ _).mp (by cbv)
  have step : Par (dapp sweep r) ((sample (.var 0)).dinst r) := .dbeta (.refl _)
  have simplified : (sample (.var 0)).dinst r = sample r := by
    simp [sample, dinst, dsub, Dim.single, Dim.cons, bit]
  rw [simplified] at step
  exact evaluate_eq.mpr ⟨.dapp h, step.steps, rfl⟩

-- Pointwise, the given line supplies the path between the endpoint
-- evaluations. Abstracting over the input yields the line of functions.
theorem sweep_path :
    HasPath [] sampleType (sample Dim.zero) (sample Dim.one) sweep := by
  have ht : HasType [] (line bit) (.univ 1) := by
    exact (check_iff _ _).mp (by cbv)
  have point : HasType [line bit] (var 0) (line bit) := .var (.here (a := line bit))
  have h : HasPath [line bit] bit (dapp (var 0) Dim.zero) (dapp (var 0) Dim.one) (var 0) :=
    ⟨point, ⟨.dapp point, .refl _⟩, ⟨.dapp point, .refl _⟩⟩
  exact HasPath.funExt ht h

-- Sampling the two endpoints gives distinct normal functions.
-- The path of functions witnesses agreement of the induced transports.
theorem sweep_square :
    (sampleRoute Dim.zero).path.Homotopic (sampleRoute Dim.one).path :=
  Kan.Route.homotopic_of_path _ _ Word.boolDecoder sweep_path

theorem distinct_ends : ¬ Conv (sample Dim.zero) (sample Dim.one) := by
  intro h
  have e := h.normal rfl rfl
  cases e

theorem wrong_end_rejected :
    (checkPath sampleType (sample Dim.zero) (sample Dim.zero) sweep).isOk = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (checkPath_iff _ _ _ _).mp ok
  exact distinct_ends (h.right.2.symm.trans sweep_path.right.2)

def horizontal := Dim.var 0
def vertical := Dim.var 1
def tile := sample (horizontal.meet vertical)

def edges := square (sample Dim.zero) (sample vertical) (sample Dim.zero) (sample horizontal)

-- This change agrees at all four corners but breaks the left edge.
def bentEdge := sample (vertical.meet vertical.rev)
def bent := square bentEdge (sample vertical) (sample Dim.zero) (sample horizontal)

private theorem sample_subst (r : Dim) (θ : Nat → Dim) :
    (sample r).dsub θ = sample (r.subst θ) := by simp [sample, bit, dsub]

theorem bent_rejected : (checkCube sampleType tile bent).isOk = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have fill := (checkCube_iff _ _ _).mp ok
  let θ := Dim.single Dim.zero
  have left := fill.2 ⟨horizontal.rev, bentEdge⟩ (by simp [bent, square, horizontal]) θ
    (by simp [horizontal, Dim.zero, Dim.one, θ, Dim.single, Dim.cons])
  have eq : (tile.dsub θ) = (bentEdge.dsub θ) :=
    left.2.normal (by rw [normal_dsub]; rfl) (by rw [normal_dsub]; rfl)
  simp only [tile, bentEdge, sample_subst, Dim.subst_meet, Dim.subst_rev, horizontal, vertical,
    Dim.subst_var, θ, Dim.single, Dim.cons, Dim.zero_meet] at eq
  exact (Dim.interior 0).1 (Tm.dapp.inj (Tm.lam.inj eq).2).2.symm

-- Ask for the sampling coordinate, without supplying the interior.
-- The left edge may have a different value away from the corners.
def walls (left : Dim) : List Dim.Wall :=
  [⟨horizontal.rev, left⟩, ⟨horizontal, vertical⟩,
   ⟨vertical.rev, Dim.zero⟩, ⟨vertical, horizontal⟩]

def bentCoord := vertical.meet vertical.rev

def inferredTile (left : Dim) := sample (Dim.extend (walls left))

theorem straight_interior : inferredTile Dim.zero = tile := by cbv

theorem bent_filled : Fills [] sampleType (inferredTile bentCoord) bent := by
  have ok : Dim.Compatible (walls bentCoord) := (Dim.solve_iff _).mp (by cbv)
  obtain ⟨h, step, _⟩ := evaluate_eq.mp (sample_at (Dim.extend (walls bentCoord)))
  exact ok.extend.fills sample (h.preserveSteps .nil step)
    fun θ v e => by rw [sample_subst, sample_subst, e]

theorem curved_interior : inferredTile bentCoord ≠ tile := by
  intro e
  have edge : (inferredTile bentCoord).dsub (Dim.cons Dim.zero Dim.shift) = bentEdge := by cbv
  rw [e] at edge
  have c : tile.dsub (Dim.cons Dim.zero Dim.shift) = sample Dim.zero := by cbv
  rw [c] at edge
  exact (Dim.interior 1).1 (Tm.dapp.inj (Tm.lam.inj edge).2).2.symm

-- Evaluate a square of Booleans at two independent coordinates.
-- Going along its bottom and then up the right edge composes to a
-- diagonal when the second coordinate is filled by their meet.
def observeType := pi (line (line bit)) bit
def observe (i j : Dim) := lam (line (line bit)) (dapp (dapp (var 0) i) j)
def across := dlam (observe horizontal Dim.zero)
def upward := dlam (observe Dim.one horizontal)
def diagonal := dlam (observe horizontal horizontal)
def diagonalSquare := observe horizontal (horizontal.meet vertical)

def around := composePaths observeType (observe Dim.zero Dim.zero) (observe Dim.one Dim.zero)
  (observe Dim.one Dim.one) across upward

private theorem observe_typed (r s : Dim) : HasType [] (observe r s) observeType := by
  have ty : HasType [] (line (line bit)) (univ 1) := (check_iff _ _).mp (by cbv)
  have arg : HasType [line (line bit)] (var 0) (line (line bit)) := .var (.here (a := line (line bit)))
  have p : HasType [line (line bit)] (dapp (var 0) r) (line bit) := .dapp arg
  exact .lam ty (.dapp p)

private theorem observe_subst (r s : Dim) (θ : Nat → Dim) :
    (observe r s).dsub θ = observe (r.subst θ) (s.subst θ) := by simp [observe, bit, dsub]

private theorem observe_at (r s t : Dim) :
    Conv (dapp (dlam (observe r s)) t)
      (observe (r.subst (Dim.single t)) (s.subst (Dim.single t))) := by
  apply (Par.dbeta (.refl _)).steps.conv.trans
  rw [dinst, observe_subst]

private theorem trace (r s : Dim) :
    HasPath [] observeType.dwk
      (observe (r.subst (Dim.single Dim.zero)) (s.subst (Dim.single Dim.zero)))
      (observe (r.subst (Dim.single Dim.one)) (s.subst (Dim.single Dim.one)))
      (dlam (observe r s)) :=
  ⟨.dlam (observe_typed _ _), ⟨observe_typed _ _, observe_at _ _ _⟩,
    ⟨observe_typed _ _, observe_at _ _ _⟩⟩

private theorem rev_zero {r : Dim} (e : r.rev = Dim.one) : r = Dim.zero := by
  rw [← Dim.rev_rev r, e]; rfl

-- The two disjoint endpoints form a coherent partial element. Its
-- proposed values still cannot be endpoints of a single Boolean line.
def opposite : List Side := [⟨horizontal.rev, yes⟩, ⟨horizontal, no⟩]

theorem opposite_coherent : IsBoundary [] bit opposite := by
  have ty : HasType [] bit (.univ 1) := (check_iff _ _).mp (by cbv)
  refine ⟨⟨1, ty⟩, ?_, ?_⟩
  · intro s mem θ _
    simp only [opposite, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (Word.typed true).dsub θ
    · exact (Word.typed false).dsub θ
  · intro s m r n θ es er
    simp only [opposite, List.mem_cons, List.not_mem_nil, or_false] at m n
    rcases m with rfl | rfl <;> rcases n with rfl | rfl
    · exact .refl _
    · simp only [Dim.subst_rev, Dim.subst_var, horizontal] at es er
      cases (rev_zero es).symm.trans er
    · simp only [Dim.subst_rev, Dim.subst_var, horizontal] at es er
      cases (rev_zero er).symm.trans es
    · exact .refl _

theorem opposite_unfillable (t : Tm) : ¬ Fills [] bit t opposite := by
  intro fill
  have e := fill.erase_agreement (s := ⟨horizontal.rev, yes⟩) (r := ⟨horizontal, no⟩)
    (θ := Dim.single Dim.zero) (η := Dim.single Dim.one) (by simp [opposite]) (by simp [opposite])
    (by simp [horizontal, Dim.single, Dim.cons, Dim.zero, Dim.one])
    (by simp [horizontal, Dim.single, Dim.cons])
  cases e.normal rfl rfl

theorem around_square : Composes [] observeType (observe Dim.zero Dim.zero)
    (observe Dim.one Dim.zero) (observe Dim.one Dim.one) across upward diagonalSquare := by
  have bottom : HasPath [] observeType.dwk (observe Dim.zero Dim.zero) (observe Dim.one Dim.zero)
      across := by simpa [across, horizontal, Dim.single, Dim.cons, Dim.zero] using trace horizontal Dim.zero
  have right : HasPath [] observeType.dwk (observe Dim.one Dim.zero) (observe Dim.one Dim.one)
      upward := by simpa [upward, horizontal, Dim.single, Dim.cons, Dim.one] using trace Dim.one horizontal
  refine ⟨bottom, right, observe_typed _ _, ?_⟩
  simp only [horn, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro θ eq
    simp only [Dim.subst_rev, Dim.subst_var] at eq
  · have h := rev_zero eq
    simp only [diagonalSquare, observe_subst, horizontal, Dim.subst_meet, Dim.subst_var, h,
      Dim.zero_meet]
    exact ⟨observe_typed _ _, .refl _⟩
  · have closed : upward.overSquare.dsub θ = upward := by
      simp [upward, horizontal, overSquare, dwk, dsub, observe_subst, Dim.up, Dim.one]
    simp only [diagonalSquare, observe_subst, horizontal, vertical, Dim.subst_meet, Dim.subst_var,
      eq, Dim.one_meet, dsub, closed]
    refine ⟨.dapp right.line, ?_⟩
    simpa [upward, horizontal, Dim.single, Dim.cons, Dim.one] using (observe_at Dim.one horizontal (θ 1)).symm
  · have h := rev_zero eq
    have closed : across.overSquare.dsub θ = across := by
      simp [across, horizontal, overSquare, dwk, dsub, observe_subst, Dim.up, Dim.zero]
    simp only [diagonalSquare, observe_subst, horizontal, vertical, Dim.subst_meet, Dim.subst_var,
      h, Dim.meet_zero, dsub, closed]
    refine ⟨.dapp bottom.line, ?_⟩
    simpa [across, horizontal, Dim.single, Dim.cons, Dim.zero] using (observe_at horizontal Dim.zero (θ 0)).symm

theorem diagonal_path :
    HasPath [] observeType.dwk (observe Dim.zero Dim.zero) (observe Dim.one Dim.one) diagonal := by
  have eq : diagonalSquare.top = diagonal := by cbv
  rw [← eq]
  exact around_square.path

-- Each function has the form λ x y z A t f. body. Inside body the
-- arguments have indices 5, 4, 3 and the two choices have indices 1, 0.
private def boolean3 (body : Tm) :=
  lam bit (lam bit (lam bit (lam (univ 0) (lam (var 0) (lam (var 1) body)))))

private def choose (b t f : Tm) := app (app (app b (var 2)) t) f
private def testBit (i : Nat) := choose (var i) (var 1) (var 0)

-- Take x from a constant line at the coordinate selected by the given
-- function, then use x to select y or z.
def chooseUsing :=
  lam sampleType (boolean3
    (choose (app (var 6) (dlam (var 5))) (testBit 4) (testBit 3)))

def selectAt (r : Dim) := app chooseUsing (sample r)

theorem select_path :
    HasPath [] Word.ternary.dwk (selectAt Dim.zero) (selectAt Dim.one) (chooseUsing.ap sweep) := by
  have h : HasType [] chooseUsing (.pi sampleType Word.ternary) := (check_iff _ _).mp (by cbv)
  exact HasPath.ap .nil h sweep_path

theorem select_same_code :
    Word.compile (selectAt Dim.zero) = Word.compile (selectAt Dim.one) :=
  Word.compile_path select_path

def majority :=
  let z := testBit 3
  boolean3 (choose (var 5) (choose (var 4) (var 1) z) (choose (var 4) z (var 0)))

def parity :=
  let z := testBit 3
  let nz := choose (var 3) (var 0) (var 1)
  boolean3 (choose (var 5) (choose (var 4) z nz) (choose (var 4) nz z))

-- Build a source term for a table whose bit 4*x + 2*y + z is the
-- answer on (x, y, z). The checker still verifies the generated term.
def fromTable (table : Nat) : Tm :=
  let leaf := fun i => if table.testBit i then var 1 else var 0
  let onZ := fun i => choose (var 3) (leaf (i+1)) (leaf i)
  let onY := fun i => choose (var 4) (onZ (i+2)) (onZ i)
  boolean3 (choose (var 5) (onY 4) (onY 0))

end Jihoo.Examples
