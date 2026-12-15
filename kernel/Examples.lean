import Word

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
