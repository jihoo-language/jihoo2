import Word.PathCheck

/-! Named definitions share both the checked path and the results of
    running its programs. No table is built during type inference. -/
namespace Jihoo.Proof
open Kan

private def domain? : Tm → Option Domain
  | .sigma a b => Domain.prod <$> domain? a <*> domain? b
  | .line a => Domain.lines <$> domain? a
  | t => if t = Word.bit then some .bit else none

private def table (a : Code) : Table a.Elem :=
  match domain? a.ty with
  | none => .direct
  | some d => if h : d.code = a then h ▸ d.enumerate.table else .direct

variable {a b : Code}

/-- Use the program's existing action when computing a new row. The
    program may already be a composition of several shared functions. -/
private def memo (p : Program a b) : Program a b :=
  let plan := Thunk.mk fun _ => table a
  let rows := Thunk.mk fun _ => plan.get.build p.run
  p.withRun (fun x => plan.get.read rows.get x) fun x => plan.get.correct p.run x

private theorem memo_eq (p : Program a b) : memo p = p := Program.ext rfl

private def share (e : Equivalence a b) : Equivalence a b where
  forward := memo e.forward
  backward := memo e.backward
  left x := by rw [memo_eq,memo_eq]; exact e.left x
  right y := by rw [memo_eq,memo_eq]; exact e.right y

private theorem share_eq (e : Equivalence a b) : share e = e := Equivalence.ext rfl rfl

def Checked.share (c : Checked) : Checked :=
  .ofRoute (a := c.source) (b := c.target)
    ⟨c.route.path, Proof.share c.route.code, by rw [share_eq]; exact c.route.correct⟩

theorem Checked.share_eq (c : Checked) : c.share = c := by
  unfold share
  simp only [Proof.share_eq]
  rfl

namespace Scope

def define (env : Scope) (e : Expr) : Except Error Scope := do
  let c ← e.infer env
  return env.push c.share

theorem define_eq (env next : Scope) (e : Expr) :
    define env e = .ok next ↔ ∃ c, Derives e c env ∧ next = env.push c := by
  simp only [define,bind_ok,Expr.infer_eq,pure_ok,Checked.share_eq]

theorem Realizes.define {env next : Scope} {lib : Array Expr} {e : Expr}
    (h : Realizes env lib) (ok : Scope.define env e = .ok next) :
    Realizes next (lib.push (e.expand lib)) := by
  obtain ⟨c,d,rfl⟩ := (define_eq _ _ _).mp ok
  exact h.push ((e.infer_eq _ env).mpr d)

/-- Validate a sequence in order. Only earlier results are available
    to the next definition. -/
def load (defs : List Expr) : Except Error Scope := defs.foldlM define #[]

def library (defs : List Expr) : Array Expr :=
  defs.foldl (fun lib e => lib.push (e.expand lib)) #[]

private theorem extend (defs : List Expr) {env next : Scope} {lib : Array Expr}
    (h : Realizes env lib) (ok : defs.foldlM define env = .ok next) :
    Realizes next (defs.foldl (fun l e => l.push (e.expand l)) lib) := by
  induction defs generalizing env lib with
  | nil =>
    cases Except.ok.inj (show Except.ok env = .ok next from ok)
    exact h
  | cons e es ih =>
    rw [List.foldlM_cons,bind_ok] at ok
    obtain ⟨_,v,w⟩ := ok
    exact ih (h.define v) w

theorem load_correct {defs : List Expr} {env : Scope} (ok : load defs = .ok env) :
    Realizes env (library defs) :=
  extend defs Realizes.empty ok

end Scope
end Jihoo.Proof
