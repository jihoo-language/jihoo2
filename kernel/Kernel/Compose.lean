import Kernel.Fill

/-! A composition square has a constant left edge and two prescribed
    adjacent edges. The top edge must connect the outer endpoints. -/
namespace Jihoo
open Tm

/-- Reserve the first two coordinates for the square. -/
abbrev Tm.overSquare (t : Tm) := t.dwk.dwk

def horn (x p q : Tm) : List Side :=
  let i := Dim.var 0
  let j := Dim.var 1
  [⟨i.rev, x.overSquare⟩, ⟨i, .dapp q.overSquare j⟩, ⟨j.rev, .dapp p.overSquare i⟩]

structure Composes (Γ : Ctx) (a x y z p q f : Tm) : Prop where
  first : HasPath Γ a.dwk x y p
  second : HasPath Γ a.dwk y z q
  square : Fills (Γ.map Tm.overSquare) a.overSquare f (horn x p q)

private def topFace := Dim.up (Dim.single Dim.one)
private def corner (r : Dim) := Dim.cons r (Dim.single Dim.one)

def Tm.top (f : Tm) := dlam (f.dsub topFace)

private theorem restrict_top (t : Tm) : t.overSquare.dsub topFace = t.dwk := by
  rw [topFace, overSquare, dsub_dwk, ← Tm.dinst, dinst_dwk]

private theorem restrict_corner (t : Tm) (r : Dim) :
    t.overSquare.dsub (corner r) = t := by
  rw [overSquare, dwk, dsub_dsub, corner, Dim.shift_cons, ← Tm.dinst, dinst_dwk]

private theorem top_at (f : Tm) (r : Dim) :
    Conv (.dapp f.top r) (f.dsub (corner r)) := by
  apply (Par.dbeta (.refl (f.dsub topFace))).steps.conv.trans
  rw [topFace, dinst, dsub_dsub, Dim.up_cons, corner]

variable {Γ : Ctx} {a x y z p q f : Tm}

theorem Composes.path (h : Composes Γ a x y z p q f) : HasPath Γ a.dwk x z f.top := by
  have ht := h.square.1.dsub topFace
  have map : dsub topFace ∘ Tm.overSquare = dwk := funext restrict_top
  rw [List.map_map, map, restrict_top] at ht
  have l := h.square.2 ⟨(Dim.var 0).rev, x.overSquare⟩ (by simp [horn])
    (corner Dim.zero) (by simp [corner, Dim.cons, Dim.zero, Dim.one])
  have r := h.square.2 ⟨Dim.var 0, .dapp q.overSquare (.var 1)⟩ (by simp [horn])
    (corner Dim.one) (by simp [corner, Dim.cons])
  refine ⟨.dlam ht, ⟨h.first.left.1, (top_at _ _).trans ?_⟩,
    ⟨h.second.right.1, (top_at _ _).trans (Conv.trans ?_ h.second.right.2)⟩⟩
  · simpa only [restrict_corner] using l.2
  · have e := r.2
    simp only [dsub, restrict_corner, Dim.subst_var] at e
    exact e

/-- A shape-directed proposal for the interior, checked below. The
    bottom is independent of the fresh vertical coordinate. At the
    left edge it is specialized at horizontal zero. Keep coordinates
    shared by both sides constant through the interior. -/
private def coordinate (depth : Nat) (bottom right : Dim) : Dim :=
  if bottom = right then bottom else
    let i := Dim.var depth
    let j := Dim.var (depth + 1)
    let left := bottom.subst fun k => if k = depth then Dim.zero else Dim.var k
    Dim.extend [⟨i.rev, left⟩, ⟨i, right⟩, ⟨j.rev, bottom⟩]

private def interpolate (d : Nat) : Tm → Tm → Tm
  | .pi a b, .pi c e => .pi (interpolate d a c) (interpolate d b e)
  | .lam a b, .lam c e => .lam (interpolate d a c) (interpolate d b e)
  | .app a b, .app c e => .app (interpolate d a c) (interpolate d b e)
  | .sigma a b, .sigma c e => .sigma (interpolate d a c) (interpolate d b e)
  | .pair a b c, .pair e g h =>
    .pair (interpolate d a e) (interpolate d b g) (interpolate d c h)
  | .fst t, .fst u => .fst (interpolate d t u)
  | .snd t, .snd u => .snd (interpolate d t u)
  | .line t, .line u => .line (interpolate (d+1) t u)
  | .dlam t, .dlam u => .dlam (interpolate (d+1) t u)
  | .dapp t r, .dapp u s => .dapp (interpolate d t u) (coordinate d r s)
  | t, _ => t

inductive ComposeError where
  | first (why : PathError)
  | second (why : PathError)
  | proposal (why : CubeError)
  deriving Repr, DecidableEq

private theorem overSquare_wf (wf : WellFormed Γ) : WellFormed (Γ.map Tm.overSquare) := by
  have h := (wf.dsub Dim.shift).dsub Dim.shift
  rw [List.map_map] at h
  exact h

/-- Interpolate the normal forms of the two adjacent edges. Success
    certifies the whole square. A rejected proposal only rules out
    this candidate, and makes no claim about other possible fillings. -/
def composeIn (wf : WellFormed Γ) (a x y z p q : Tm) :
    Except ComposeError { f : Tm // Composes Γ a x y z p q f } :=
  match checkPathIn wf a.dwk x y p with
  | .error e _ => .error (.first e)
  | .ok left =>
    match checkPathIn wf a.dwk y z q with
    | .error e _ => .error (.second e)
    | .ok right =>
      let pn := normalize p (left.line.normalizes wf)
      let qn := normalize q (right.line.normalizes wf)
      let bottom := ((pn.dsub Dim.shift).dsub Dim.shift).dapp (Dim.var 0)
      let side := ((qn.dsub Dim.shift).dsub Dim.shift).dapp (Dim.var 1)
      let f := interpolate 0 bottom.val side.val
      match checkCubeIn (overSquare_wf wf) a.overSquare f (horn x p q) with
      | .ok h => .ok ⟨f, left, right, h⟩
      | .error e _ => .error (.proposal e)

def composePaths := composeIn .nil

end Jihoo
