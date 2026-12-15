import Word.PathRun

namespace Jihoo.Proof
open Kan

/-- A raw system contains only guard expressions and path syntax. -/
abbrev Walls := List (Dim × Expr)

inductive WallError where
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

private def panel (a : Code) (φ : Dim) (e : Expr) : Except Issue (Panel a) := do
  let c ← e.infer.mapError Issue.path
  attach a φ c

private theorem panel_eq {φ : Dim} {e : Expr} {s : Panel a} :
    panel a φ e = .ok s ↔ s.guard = φ ∧ Derives e (.ofRoute s.route) := by
  simp only [panel,bind_ok,mapped_ok,Expr.infer_eq,attach_eq]
  constructor
  · rintro ⟨_,h,hg,rfl⟩; exact ⟨hg,h⟩
  · rintro ⟨hg,h⟩; exact ⟨_,h,hg,rfl⟩

def Describes : Walls → List (Panel a) → Prop
  | [], ps => ps = []
  | (φ,e) :: ws, ps => ∃ s : Panel a, (s.guard = φ ∧ Derives e (.ofRoute s.route)) ∧
      ∃ rest, Describes ws rest ∧ ps = s :: rest

private def collect (a : Code) (i : Nat) : Walls → Except WallError (List (Panel a))
  | [] => pure []
  | (φ,p) :: ws => do
    let s ← (panel a φ p).mapError (.panel i)
    let rest ← collect a (i+1) ws
    return s :: rest

private theorem collect_eq (ws : Walls) (i : Nat) (ps : List (Panel a)) :
    collect a i ws = .ok ps ↔ Describes ws ps := by
  induction ws generalizing i ps with
  | nil => exact pure_ok
  | cons w ws ih =>
    cases w
    simp only [collect,bind_ok,mapped_ok,pure_ok,panel_eq,ih,Describes]

def infer (d : Domain) (ws : Walls) : Except WallError (Tube d.code) := do
  let ps ← collect d.code 0 ws
  (Tube.assemble d.enumerate ps).mapError WallError.overlap

theorem infer_eq (d : Domain) (ws : Walls) (t : Tube d.code) :
    infer d ws = .ok t ↔ Describes ws t.panels := by
  simp only [infer,bind_ok,collect_eq,mapped_ok,Tube.assemble_eq,exists_eq_right']

theorem infer_iff (d : Domain) (ws : Walls) :
    (infer d ws).isOk ↔ ∃ ps : List (Panel d.code),
      Describes ws ps ∧ Compatible (ps.map Panel.wall) := by
  rw [success]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t.panels,(infer_eq d ws t).mp e,t.valid⟩
  · rintro ⟨ps,h,ok⟩
    exact ⟨⟨ps,ok⟩,(infer_eq _ _ _).mpr h⟩

def run (d : Domain) (ws : Walls) (θ : Stage) (input : Tm) :
    Except WallError (Tm × Tm) := do
  let t ← infer d ws
  let r ← (t.run θ input).mapError WallError.input
  return (r.1.ty,r.2.val)

theorem run_eq (d : Domain) (ws : Walls) (θ : Stage) (input ty value : Tm) :
    run d ws θ input = .ok (ty,value) ↔
      ∃ t : Tube d.code, Describes ws t.panels ∧
      ∃ x : d.code.Elem, (HasType [] input d.code.ty ∧ Conv input x.val) ∧
        (ty,value) = ((t.result x θ).1.ty,(t.result x θ).2.val) := by
  simp only [run,bind_ok,infer_eq,mapped_ok,Tube.run_eq,pure_ok]
  constructor
  · rintro ⟨t,h,_,⟨x,k,rfl⟩,out⟩; exact ⟨t,h,x,k,out⟩
  · rintro ⟨t,h,x,k,out⟩; exact ⟨t,h,_,⟨x,k,rfl⟩,out⟩

end Walls
end Jihoo.Proof
