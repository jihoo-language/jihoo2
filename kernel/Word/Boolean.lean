import Kernel

namespace Jihoo.Word
open Tm

-- A Boolean chooses one of two inputs of the same type.
def bit := pi (univ 0) (pi (var 0) (pi (var 1) (var 2)))
def yes := lam (univ 0) (lam (var 0) (lam (var 1) (var 1)))
def no := lam (univ 0) (lam (var 0) (lam (var 1) (var 0)))

-- λ b A x y. b A y x
def flip := lam bit (lam (univ 0) (lam (var 0) (lam (var 1)
  (app (app (app (var 3) (var 2)) (var 0)) (var 1)))))

def lit (b : Bool) := if b then yes else no

theorem typed (b : Bool) : HasType [] (lit b) bit := by
  cases b <;> exact (check_iff _ _).mp (by cbv)

theorem normal (b : Bool) : (lit b).normal := by cases b <;> rfl

private theorem extend {Γ : Ctx} {a : Tm} (g : Atomic Γ)
    (h : a.head = .sort ∨ a.head = .index) : Atomic (a :: Γ) := by
  have base {b : Tm} (e : b.head = .sort ∨ b.head = .index) :
      headStep b.wk = none ∧ (b.wk.head = .sort ∨ b.wk.head = .index) := by
    cases b <;> simp [head] at e <;> exact ⟨rfl, by simp [wk, rename, head]⟩
  intro i b l
  cases l with
  | here => exact base h
  | there r => exact base (g r).2

private theorem arrow {Γ : Ctx} {a b t : Tm} (g : Atomic Γ)
    (h : HasType Γ t (.pi a b)) (d : t.normal) (na : a.normal) (wf : WellFormed Γ) :
    ∃ u, t = .lam a u ∧ HasType (a :: Γ) u b ∧ u.normal := by
  obtain ⟨_, sort⟩ := h.valid wf
  obtain ⟨_, _, _, ty⟩ := sort.pi_inv
  have e := g.function h d
  cases t <;> cases e
  obtain ⟨_, _, ha, hu, c⟩ := h.lam_inv
  simp only [Tm.normal, Bool.and_eq_true] at d
  cases c.pi_inv.1.normal d.1 na
  exact ⟨_, rfl, hu.conv c.pi_inv.2 ty, d.2⟩

theorem canonical {t : Tm} (h : HasType [] t bit) (d : t.normal) : t = yes ∨ t = no := by
  have empty : Atomic [] := by intro k b l; cases l
  have first : Atomic [univ 0] := extend empty (.inl rfl)
  have second : Atomic [var 0, univ 0] := extend first (.inr rfl)
  have third : Atomic [var 1, var 0, univ 0] := extend second (.inr rfl)
  have wf : WellFormed [univ 0] := .cons .nil (.univ 0)
  have wf' : WellFormed [var 0, univ 0] := .cons wf (.var (.here (a := univ 0)))
  obtain ⟨_, rfl, h₁, d₁⟩ := arrow empty h d rfl .nil
  obtain ⟨_, rfl, h₂, d₂⟩ := arrow first h₁ d₁ rfl wf
  obtain ⟨v, rfl, hv, dv⟩ := arrow second h₂ d₂ rfl wf'
  have e := third.element hv dv
  cases v <;> cases e
  obtain ⟨_, l, c⟩ := premises hv
  simp only [Premises] at l
  cases l with
  | here => exact .inr rfl
  | there l =>
    cases l with
    | here => exact .inl rfl
    | there l =>
      cases l with
      | here => cases c.head rfl rfl
      | there v => cases v

/-- For Boolean boundaries the two normal forms suffice to decide
    existence of a filling, even with arbitrary free dimensions. -/
theorem filling_iff (sides : List Side) :
    (∃ t, Fills [] bit t sides) ↔ Fills [] bit no sides ∨ Fills [] bit yes sides := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨u, steps, done⟩ := h.1.normalizes .nil
    have hu := h.reduce .nil steps
    rcases canonical hu.1 done with rfl | rfl
    · exact .inr hu
    · exact .inl hu
  · rintro (h | h) <;> exact ⟨_, h⟩

def fill (sides : List Side) :
    Except (CubeError × CubeError) { b : Bool // Fills [] bit (lit b) sides } :=
  match checkCube bit no sides with
  | .ok h => .ok ⟨false, h⟩
  | .error first _ =>
    match checkCube bit yes sides with
    | .ok h => .ok ⟨true, h⟩
    | .error second _ => .error (first, second)

theorem fill_iff (sides : List Side) :
    (fill sides).isOk ↔ ∃ t, Fills [] bit t sides := by
  rw [filling_iff, ← checkCube_iff bit no sides, ← checkCube_iff bit yes sides]
  unfold fill
  cases checkCube bit no sides <;> cases checkCube bit yes sides <;>
    simp [Verdict.isOk] <;> rfl

private theorem read_correct (t : Tm) (h : HasType [] t bit)
    {v : Run} (p : t.erase.Produces v) : Steps t (lit (decide (v = yes.erase))) := by
  obtain ⟨u, st, d⟩ := h.normalizes .nil
  have hu := h.preserveSteps .nil st
  have eq : v = u.erase :=
    p.unique ⟨st.erase, by rw [← Run.embed_normal]; exact hu.erase_normal d⟩
  rw [eq]
  rcases canonical hu d with rfl | rfl <;> exact st

/-- Read a checked Boolean from the erased evaluator. Canonicity
    proves that there is no third result to handle. -/
def read (t : Tm) (h : HasType [] t bit) : { b : Bool // Steps t (lit b) } :=
  let v := t.erase.eval (h.erased_normalizes .nil)
  ⟨decide (v.val = yes.erase), read_correct t h v.property⟩

def ternary := pi bit (pi bit (pi bit bit))

def apply3 (f : Tm) (x y z : Bool) := app (app (app f (lit x)) (lit y)) (lit z)

theorem apply3_typed {f : Tm} (h : HasType [] f ternary) (x y z : Bool) :
    HasType [] (apply3 f x y z) bit := by
  have hx : HasType [] (app f (lit x)) (pi bit (pi bit bit)) := .app h (typed x)
  have hy : HasType [] (app (app f (lit x)) (lit y)) (pi bit bit) := .app hx (typed y)
  exact .app hy (typed z)

end Jihoo.Word
