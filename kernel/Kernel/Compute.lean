import Kernel.Preservation

namespace Jihoo
open Tm

/-- A weak-head step follows only the function or projected component.
    It leaves arguments, annotations and binder bodies alone. -/
def headStep : (t : Tm) → Option { u // Par t u }
  | .app (.lam _ body) x => some ⟨body.inst x, .beta (.refl _) (.refl _)⟩
  | .app f x => (headStep f).map fun g => ⟨.app g.val x, .app g.property (.refl _)⟩
  | .fst (.pair x _ _) => some ⟨x, .first (.refl _)⟩
  | .fst t => (headStep t).map fun u => ⟨.fst u.val, .fst u.property⟩
  | .snd (.pair _ y _) => some ⟨y, .second (.refl _)⟩
  | .snd t => (headStep t).map fun u => ⟨.snd u.val, .snd u.property⟩
  | .dapp (.dlam t) r => some ⟨t.dinst r, .dbeta (.refl _)⟩
  | .dapp p r => (headStep p).map fun q => ⟨.dapp q.val r, .dapp q.property⟩
  | _ => none

/-- Weak-head forms with different constructors cannot be convertible.
    Applications and projections are grouped as eliminations. -/
inductive Head where
  | index | sort | pi | lam | sigma | pair | line | dlam | elimination
  deriving DecidableEq

def Tm.head : Tm → Head
  | .var _ => .index
  | .univ _ => .sort
  | .pi .. => .pi
  | .lam .. => .lam
  | .sigma .. => .sigma
  | .pair .. => .pair
  | .line .. => .line
  | .dlam .. => .dlam
  | _ => .elimination

variable {a b t u : Tm}

theorem app_halt : headStep (.app a b) = none ↔ headStep a = none ∧ a.head ≠ .lam := by
  cases a <;> simp [headStep, head]

theorem fst_halt : headStep (.fst a) = none ↔ headStep a = none ∧ a.head ≠ .pair := by
  cases a <;> simp [headStep, head]

theorem snd_halt : headStep (.snd a) = none ↔ headStep a = none ∧ a.head ≠ .pair := by
  cases a <;> simp [headStep, head]

theorem dapp_halt {r : Dim} : headStep (.dapp t r) = none ↔ headStep t = none ∧ t.head ≠ .dlam := by
  cases t <;> simp [headStep, head]

theorem Par.head (h : Par t u) (done : headStep t = none) :
    headStep u = none ∧ t.head = u.head := by
  induction h with
  | app _ _ ih _ =>
    obtain ⟨d, n⟩ := app_halt.mp done
    obtain ⟨d', e⟩ := ih d
    exact ⟨app_halt.mpr ⟨d', e ▸ n⟩, rfl⟩
  | fst _ ih =>
    obtain ⟨d, n⟩ := fst_halt.mp done
    obtain ⟨d', e⟩ := ih d
    exact ⟨fst_halt.mpr ⟨d', e ▸ n⟩, rfl⟩
  | snd _ ih =>
    obtain ⟨d, n⟩ := snd_halt.mp done
    obtain ⟨d', e⟩ := ih d
    exact ⟨snd_halt.mpr ⟨d', e ▸ n⟩, rfl⟩
  | dapp _ ih =>
    obtain ⟨d, n⟩ := dapp_halt.mp done
    obtain ⟨d', e⟩ := ih d
    exact ⟨dapp_halt.mpr ⟨d', e ▸ n⟩, rfl⟩
  | beta | dbeta | first | second => simp [headStep] at done
  | _ => exact ⟨rfl, rfl⟩

theorem Steps.head (h : Steps t u) (done : headStep t = none) : t.head = u.head := by
  induction h with
  | refl => rfl
  | step p _ ih => exact (p.head done).2.trans (ih (p.head done).1)

theorem Conv.head (h : Conv t u) (ht : headStep t = none) (hu : headStep u = none) :
    t.head = u.head := by
  obtain ⟨_, l, r⟩ := h
  exact (l.head ht).trans (r.head hu).symm

/-- Check for redexes under every binder and in annotations.
    A development that returns its input can still contain redexes. -/
def Tm.normal : Tm → Bool
  | .var _ | .univ _ => true
  | .pi a b | .lam a b | .sigma a b => a.normal && b.normal
  | .pair x y b => x.normal && y.normal && b.normal
  | .app f x => f.head != .lam && f.normal && x.normal
  | .fst p | .snd p => p.head != .pair && p.normal
  | .line a | .dlam a => a.normal
  | .dapp p _ => p.head != .dlam && p.normal

theorem Par.normal (p : Par t u) (h : t.normal) : t = u := by
  induction p <;> simp [Tm.normal, Tm.head] at h <;> simp_all

theorem Steps.normal (p : Steps t u) (h : t.normal) : t = u := by
  induction p with
  | refl => rfl
  | step q _ ih => cases q.normal h; exact ih h

theorem Conv.normal (c : Conv t u) (ht : t.normal) (hu : u.normal) : t = u := by
  obtain ⟨_, l, r⟩ := c
  exact (l.normal ht).trans (r.normal hu).symm

end Jihoo
