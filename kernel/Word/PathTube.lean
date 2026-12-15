import Word.PathRun

namespace Jihoo.Proof
open Kan

/-- A raw system contains only guard expressions and path syntax. -/
abbrev Walls := List (Dim × Expr)

inductive WallError where
  | type (why : Failure)
  | panel (index : Nat) (why : Issue)
  | overlap (conflict : Conflict)
  | input (why : Failure)
  deriving Repr, DecidableEq

namespace Walls
variable {a : Code}

private def attach (a : Code) (φ : Dim) (c : Checked) : Except Issue (Panel a) :=
  if e : c.source = a then .ok (.onFace φ (e ▸ c.route))
  else .error (.source a.ty c.source.ty)

private theorem attach_eq {φ : Dim} {c : Checked} {s : Panel a} :
    attach a φ c = .ok s ↔ s.guard = φ ∧ c = .ofRoute s.route := by
  obtain ⟨ψ,b,p⟩ := s
  constructor
  · obtain ⟨x,y,q⟩ := c
    unfold attach
    simp only
    split
    · rename_i eq; cases eq
      intro e; cases e; exact ⟨rfl,rfl⟩
    · intro e; cases e
  · rintro ⟨rfl,rfl⟩
    simp [attach,Checked.ofRoute,Panel.onFace]

private def panel (env : Scope) (a : Code) (φ : Dim) (e : Expr) : Except Issue (Panel a) := do
  let c ← (e.infer env).mapError Issue.path
  attach a φ c

private theorem panel_eq {env : Scope} {φ : Dim} {e : Expr} {s : Panel a} :
    panel env a φ e = .ok s ↔ s.guard = φ ∧ Derives e (.ofRoute s.route) env := by
  simp only [panel,bind_ok,mapped_ok,Expr.infer_eq,attach_eq]
  constructor
  · rintro ⟨_,h,hg,rfl⟩; exact ⟨hg,h⟩
  · rintro ⟨hg,h⟩; exact ⟨_,h,hg,rfl⟩

def Describes (ws : Walls) (ps : List (Panel a)) (env : Scope := #[]) : Prop :=
  match ws with
  | [] => ps = []
  | (φ,e) :: ws => ∃ s : Panel a, (s.guard = φ ∧ Derives e (.ofRoute s.route) env) ∧
      ∃ rest, Describes ws rest env ∧ ps = s :: rest

private def collect (env : Scope) (a : Code) (i : Nat) : Walls → Except WallError (List (Panel a))
  | [] => pure []
  | (φ,p) :: ws => do
    let s ← (panel env a φ p).mapError (.panel i)
    let rest ← collect env a (i+1) ws
    return s :: rest

private theorem collect_eq (env : Scope) (ws : Walls) (i : Nat) (ps : List (Panel a)) :
    collect env a i ws = .ok ps ↔ Describes ws ps env := by
  induction ws generalizing i ps with
  | nil => exact pure_ok
  | cons w ws ih =>
    cases w
    simp only [collect,bind_ok,mapped_ok,pure_ok,panel_eq,ih,Describes]

def infer (d : Domain) (ws : Walls) (env : Scope := #[]) : Except WallError (Tube d.code) := do
  let ps ← collect env d.code 0 ws
  (Tube.assemble d.enumerate ps).mapError WallError.overlap

theorem infer_eq (d : Domain) (ws : Walls) (t : Tube d.code) (env : Scope := #[]) :
    infer d ws env = .ok t ↔ Describes ws t.panels env := by
  simp only [infer,bind_ok,collect_eq,mapped_ok,Tube.assemble_eq,exists_eq_right']

theorem infer_iff (d : Domain) (ws : Walls) (env : Scope := #[]) :
    (infer d ws env).isOk ↔ ∃ ps : List (Panel d.code),
      Describes ws ps env ∧ Compatible (ps.map Panel.wall) := by
  rw [success]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t.panels,(infer_eq d ws t env).mp e,t.valid⟩
  · rintro ⟨ps,h,ok⟩
    exact ⟨⟨ps,ok⟩,(infer_eq _ _ _ env).mpr h⟩

def run (d : Domain) (ws : Walls) (θ : Stage) (input : Tm) (env : Scope := #[]) :
    Except WallError (Tm × Tm) := do
  let t ← infer d ws env
  let r ← (t.run θ input).mapError WallError.input
  return (r.1.ty,r.2.val)

theorem run_eq (d : Domain) (ws : Walls) (θ : Stage) (input ty value : Tm) (env : Scope := #[]) :
    run d ws θ input env = .ok (ty,value) ↔
      ∃ t : Tube d.code, Describes ws t.panels env ∧
      ∃ x : d.code.Elem, (HasType [] input d.code.ty ∧ Conv input x.val) ∧
        (ty,value) = ((t.result x θ).1.ty,(t.result x θ).2.val) := by
  simp only [run,bind_ok,infer_eq,mapped_ok,Tube.run_eq,pure_ok]
  constructor
  · rintro ⟨t,h,_,⟨x,k,rfl⟩,out⟩; exact ⟨t,h,x,k,out⟩
  · rintro ⟨t,h,x,k,out⟩; exact ⟨t,h,_,⟨x,k,rfl⟩,out⟩

/-- Assemble over a checked type without constructing an enumeration.
    The stronger overlap condition is visible in the specification. -/
def assembleOpen (a : Code) (ws : Walls) (env : Scope := #[]) :
    Except WallError (Tube a) := do
  let ps ← collect env a 0 ws
  (Tube.symbolic (probe a) ps).mapError WallError.overlap

theorem assembleOpen_eq (a : Code) (ws : Walls) (t : Tube a) (env : Scope := #[]) :
    assembleOpen a ws env = .ok t ↔
      Describes ws t.panels env ∧ Tube.Converts (probe a) t.panels := by
  simp only [assembleOpen,bind_ok,collect_eq,mapped_ok,Tube.symbolic_eq]
  constructor
  · rintro ⟨_,h,rfl,c⟩; exact ⟨h,c⟩
  · rintro ⟨h,c⟩; exact ⟨_,h,rfl,c⟩

def runOpen (source : Tm) (ws : Walls) (θ : Stage) (input : Tm) (env : Scope := #[]) :
    Except WallError (Tm × Tm) := do
  let a ← (Code.ofType source).mapError WallError.type
  let t ← assembleOpen a ws env
  let r ← (t.run θ input).mapError WallError.input
  return (r.1.ty,r.2.val)

theorem runOpen_eq (source : Tm) (ws : Walls) (θ : Stage) (input ty value : Tm)
    (env : Scope := #[]) :
    runOpen source ws θ input env = .ok (ty,value) ↔
      ∃ a, Names source a ∧ ∃ t : Tube a,
        Describes ws t.panels env ∧ Tube.Converts (probe a) t.panels ∧
        ∃ x : a.Elem, (HasType [] input a.ty ∧ Conv input x.val) ∧
          (ty,value) = ((t.result x θ).1.ty,(t.result x θ).2.val) := by
  simp only [runOpen,bind_ok,mapped_ok,Code.ofType_eq,assembleOpen_eq,Tube.run_eq,pure_ok,Names]
  constructor
  · rintro ⟨a,h,t,⟨d,c⟩,_,⟨x,k,rfl⟩,out⟩; exact ⟨a,h,t,d,c,x,k,out⟩
  · rintro ⟨a,h,t,d,c,x,k,out⟩; exact ⟨a,h,t,⟨d,c⟩,_,⟨x,k,rfl⟩,out⟩

end Walls
end Jihoo.Proof
