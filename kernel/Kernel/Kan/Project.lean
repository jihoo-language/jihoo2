import Kernel.Normalize

/-! When substituting a wide tuple below binders, project the requested
    field before weakening the result. Lifting the whole tuple for each
    use of a single bit would revisit every sibling field. -/
namespace Jihoo.Kan
open Tm

/-- A path of projections from the input. False selects the first
    field and true selects the second. -/
abbrev Field := List Bool

namespace Field

private def apply : Field → Tm → Tm
  | [], t => t
  | false :: k, t => apply k (fst t)
  | true :: k, t => apply k (snd t)

private def get : Field → Tm → Tm
  | false :: k, .pair x _ _ => get k x
  | true :: k, .pair _ y _ => get k y
  | k, t => apply k t

private theorem map_steps {t u : Tm} (k : Field) (h : Steps t u) :
    Steps (apply k t) (apply k u) := by
  induction k generalizing t u with
  | nil => exact h
  | cons d _ ih =>
    cases d
    · exact ih (h.map fst Par.fst)
    · exact ih (h.map snd Par.snd)

private theorem get_steps (k : Field) (t : Tm) : Steps (apply k t) (get k t) := by
  induction k generalizing t with
  | nil => exact .refl _
  | cons b k ih =>
    cases b <;> cases t <;> try exact .refl _
    · exact (map_steps k (Par.first (.refl _)).steps).trans (ih _)
    · exact (map_steps k (Par.second (.refl _)).steps).trans (ih _)

private theorem wk_apply (k : Field) (t : Tm) : apply k t.wk = (apply k t).wk := by
  induction k generalizing t with
  | nil => rfl
  | cons b _ ih =>
    cases b
    · exact ih (fst t)
    · exact ih (snd t)

private theorem dwk_apply (k : Field) (t : Tm) : apply k t.dwk = (apply k t).dwk := by
  induction k generalizing t with
  | nil => rfl
  | cons b _ ih =>
    cases b
    · exact ih (fst t)
    · exact ih (snd t)

private structure Env (σ : Nat → Tm) where
  read : Nat → Field → Tm
  correct : ∀ i k, Steps (apply k (σ i)) (read i k)

variable {σ : Nat → Tm}

private def Env.base (σ : Nat → Tm) : Env σ where
  read i k := get k (σ i)
  correct i k := get_steps k (σ i)

private def Env.under (s : Env σ) : Env (up σ) where
  read
    | 0, k => apply k (var 0)
    | i+1, k => (s.read i k).wk
  correct i k := by
    cases i with
    | zero => exact .refl _
    | succ i =>
      rw [up,wk_apply]
      exact (s.correct i k).map wk fun p => p.rename Nat.succ

private def Env.dim (s : Env σ) : Env (dwk ∘ σ) where
  read i k := (s.read i k).dwk
  correct i k := by
    rw [Function.comp_apply,dwk_apply]
    exact (s.correct i k).map dwk fun p => p.dsub Dim.shift

private def visit {σ : Nat → Tm} (s : Env σ) : Tm → Field → Tm
  | .var i, k => s.read i k
  | .univ i, k => apply k (univ i)
  | .fst x, k => visit s x (false :: k)
  | .snd x, k => visit s x (true :: k)
  | .pair x y b, k =>
    match k with
    | [] => pair (visit s x []) (visit s y []) (visit s.under b [])
    | false :: l => visit s x l
    | true :: l => visit s y l
  | .pi a b, k => apply k (pi (visit s a []) (visit s.under b []))
  | .lam a t, k => apply k (lam (visit s a []) (visit s.under t []))
  | .sigma a b, k => apply k (sigma (visit s a []) (visit s.under b []))
  | .app f x, k => apply k (app (visit s f []) (visit s x []))
  | .line t, k => apply k (line (visit s.dim t []))
  | .dlam t, k => apply k (dlam (visit s.dim t []))
  | .dapp t r, k => apply k (dapp (visit s t []) r)

private theorem visit_steps (s : Env σ) (t : Tm) (k : Field) :
    Steps (apply k (t.subst σ)) (visit s t k) := by
  induction t generalizing σ k with
  | var => exact s.correct _ _
  | univ => exact .refl _
  | fst _ ih => exact ih s (false :: k)
  | snd _ ih => exact ih s (true :: k)
  | pair x y b ix iy ib =>
    rcases k with _ | ⟨_|_,k⟩
    · exact ((ix s []).map (.pair · _ _) fun p => .pair p (.refl _) (.refl _)).trans
        (((iy s []).map (.pair _ · _) fun p => .pair (.refl _) p (.refl _)).trans
          ((ib s.under []).map (.pair _ _ ·) fun p => .pair (.refl _) (.refl _) p))
    · exact (map_steps k (Par.first (.refl _)).steps).trans (ix s k)
    · exact (map_steps k (Par.second (.refl _)).steps).trans (iy s k)
  | pi _ _ ia ib =>
    exact map_steps k
      (((ia s []).map (.pi · _) fun p => .pi p (.refl _)).trans
        ((ib s.under []).map (.pi _ ·) fun p => .pi (.refl _) p))
  | lam _ _ ia it =>
    exact map_steps k
      (((ia s []).map (.lam · _) fun p => .lam p (.refl _)).trans
        ((it s.under []).map (.lam _ ·) fun p => .lam (.refl _) p))
  | sigma _ _ ia ib =>
    exact map_steps k
      (((ia s []).map (.sigma · _) fun p => .sigma p (.refl _)).trans
        ((ib s.under []).map (.sigma _ ·) fun p => .sigma (.refl _) p))
  | app _ _ i j =>
    exact map_steps k
      (((i s []).map (.app · _) fun p => .app p (.refl _)).trans
        ((j s []).map (.app _ ·) fun p => .app (.refl _) p))
  | line _ i => exact map_steps k ((i s.dim []).map line Par.line)
  | dlam _ i => exact map_steps k ((i s.dim []).map dlam Par.dlam)
  | dapp _ r i => exact map_steps k ((i s []).map (dapp · r) Par.dapp)

def substitute (σ : Nat → Tm) (t : Tm) := visit (.base σ) t []

theorem substitute_steps (σ : Nat → Tm) (t : Tm) : Steps (t.subst σ) (substitute σ t) :=
  visit_steps (.base σ) t []

/-- Use projection-aware substitution for the first beta steps.
    The ordinary normalizer finishes any remaining reductions. -/
def reduce (t : Tm) (h : Normalizes t) : NormalForm t :=
  have steps : Steps t (t.contract substitute var) := by
    simpa only [subst_var] using contract_steps (fun b τ => substitute_steps τ b) var t
  let v := normalize _ (h.conv steps.conv)
  ⟨v.val,steps.trans v.property.1,v.property.2⟩

end Field
end Jihoo.Kan
