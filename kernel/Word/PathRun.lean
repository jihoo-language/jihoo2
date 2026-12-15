import Word.PathCheck
import Word.Block

/-! Executable judgments for raw path expressions. The public operations
    below require no proof objects from the caller. -/
namespace Jihoo.Proof
open Kan

inductive Issue where
  | path (why : Error)
  | source (expected actual : Tm)
  | target (expected actual : Tm)
  | input (why : Failure)
  | endpoint (why : Route.Error)
  | action (why : Route.Difference)
  | inconclusive
  deriving Repr, DecidableEq

def accept {ε : Type} {P : Prop} : Verdict ε P → Except ε Unit
  | .ok _ => .ok ()
  | .error e _ => .error e

theorem accept_ok {ε : Type} {P : Prop} {v : Verdict ε P} : accept v = .ok () ↔ P := by
  cases v with
  | ok h => exact ⟨fun _ => h,fun _ => rfl⟩
  | error _ n => exact ⟨fun h => (by cases h),fun h => (n h).elim⟩

def Checked.expect (c : Checked) (a b : Code) : Except Issue (Route a b) :=
  if h : c.source = a then
    if k : c.target = b then .ok (h ▸ k ▸ c.route)
    else .error (.target b.ty c.target.ty)
  else .error (.source a.ty c.source.ty)

theorem Checked.expect_ok {c : Checked} {a b : Code} {p : Route a b} :
    c.expect a b = .ok p ↔ c = ofRoute p := by
  constructor
  · obtain ⟨x,y,q⟩ := c
    unfold expect
    simp only
    split
    · rename_i h; cases h
      split
      · rename_i k; cases k
        intro e; cases e; rfl
      · intro e; cases e
    · intro e; cases e
  · rintro rfl
    simp [expect, ofRoute]

namespace Expr
variable (e : Expr)

def expect (a b : Code) (env : Scope := #[]) : Except Issue (Route a b) := do
  let c ← (e.infer env).mapError Issue.path
  c.expect a b

theorem expect_eq {a b : Code} {p : Route a b} (env : Scope := #[]) :
    e.expect a b env = .ok p ↔ Derives e (.ofRoute p) env := by
  simp only [expect,bind_ok,mapped_ok,infer_eq,Checked.expect_ok,exists_eq_right]

def run (t : Tm) (env : Scope := #[]) : Except Issue (Tm × Tm) := do
  let c ← (e.infer env).mapError Issue.path
  let y ← (c.route.run t).mapError Issue.input
  return (c.target.ty,y.val)

theorem run_eq (t a u : Tm) (env : Scope := #[]) : e.run t env = .ok (a,u) ↔
    ∃ c, Derives e c env ∧ ∃ y : c.target.Elem, c.route.Connects t y.val ∧
      (a,u) = (c.target.ty,y.val) := by
  simp only [run,bind_ok,mapped_ok,pure_ok,infer_eq,Route.run_connects]

def check (t u : Tm) (env : Scope := #[]) : Except Issue Unit := do
  let c ← (e.infer env).mapError Issue.path
  (accept (c.route.check t u)).mapError Issue.endpoint

theorem check_iff (t u : Tm) (env : Scope := #[]) : e.check t u env = .ok () ↔
    ∃ c, Derives e c env ∧ c.route.Connects t u := by
  simp only [check,bind_ok,mapped_ok,infer_eq,accept_ok]

/-- The two expressions may use different inverse proofs or different
    decompositions. Compare the induced actions on the source domain. -/
def square (q : Expr) (a b : Domain) (env : Scope := #[]) : Except Issue Unit := do
  let p ← e.expect a.code b.code env
  let r ← q.expect a.code b.code env
  (accept (p.compare r a.enumerate)).mapError Issue.action

theorem square_iff (q : Expr) (a b : Domain) (env : Scope := #[]) : e.square q a b env = .ok () ↔
    ∃ p : Route a.code b.code, Derives e (.ofRoute p) env ∧
      ∃ r : Route a.code b.code, Derives q (.ofRoute r) env ∧ p.path.Homotopic r.path := by
  simp only [square,bind_ok,mapped_ok,expect_eq,accept_ok]

private def compareOpen {a b : Code} (p q : Route a b) : Except Issue Unit :=
  match Route.same (probe a) p q with
  | .isTrue _ => .ok ()
  | .isFalse _ => .error .inconclusive

private theorem compareOpen_ok {a b : Code} (p q : Route a b) :
    compareOpen p q = .ok () ↔ (probe a).Same p.lower.term q.lower.term := by
  unfold compareOpen
  cases Route.same (probe a) p q with
  | isTrue h => exact ⟨fun _ => h,fun _ => rfl⟩
  | isFalse n => exact ⟨fun h => (by cases h),fun h => (n h).elim⟩

/-- Prove a square by conversion at the inferred source. Unlike
    square, this command requires no finite enumeration. -/
def same (q : Expr) (env : Scope := #[]) : Except Issue Unit := do
  let c ← (e.infer env).mapError Issue.path
  let r ← q.expect c.source c.target env
  compareOpen c.route r

theorem same_iff (q : Expr) (env : Scope := #[]) : e.same q env = .ok () ↔
    ∃ c, Derives e c env ∧ ∃ r : Route c.source c.target, Derives q (.ofRoute r) env ∧
      (probe c.source).Same c.route.lower.term r.lower.term := by
  simp only [same,bind_ok,mapped_ok,infer_eq,expect_eq,compareOpen_ok]

theorem same_sound {q : Expr} {env : Scope} (h : e.same q env = .ok ()) :
    ∃ a b, ∃ p : Route a b, Derives e (.ofRoute p) env ∧
      ∃ r : Route a b, Derives q (.ofRoute r) env ∧ p.path.Homotopic r.path := by
  obtain ⟨⟨a,b,p⟩,hp,q,hq,v⟩ := (e.same_iff _ _).mp h
  exact ⟨a,b,p,hp,q,hq,Route.same_sound (probe a) p q v⟩

def compile (env : Scope := #[]) : Except Issue Word.Circuit := do
  let p ← e.expect Word.tripleCode Word.tripleCode env
  return Word.Circuit.compile p

theorem compile_eq (g : Word.Circuit) (env : Scope := #[]) : e.compile env = .ok g ↔
    ∃ p : Word.Loop, Derives e (.ofRoute p) env ∧ g = Word.Circuit.compile p := by
  simp only [compile,bind_ok,expect_eq,pure_ok]

theorem compile_correct {env : Scope} {g : Word.Circuit} (ok : e.compile env = .ok g) :
    ∃ p : Word.Loop, Derives e (.ofRoute p) env ∧ ∀ v : Word.Triple (BitVec 64),
      Code.family.transport (p.block 6).path (Word.Circuit.block 6 v) =
        Word.Circuit.block 6 (Word.Circuit.words g v) := by
  obtain ⟨p,h,rfl⟩ := (e.compile_eq g env).mp ok
  exact ⟨p,h,Word.Circuit.transport64 p⟩

end Expr
end Jihoo.Proof
