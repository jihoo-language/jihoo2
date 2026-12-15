import Kernel.Properties

/-! Closed terms can be shared under new ordinary binders. The property
    also holds for terms with free dimension variables. -/
namespace Jihoo
open Tm

private theorem Lookup.in_range {Γ : Ctx} {i : Nat} {a : Tm} (h : Lookup Γ i a) :
    i < Γ.length := by
  induction h with
  | here => simp
  | there _ ih => simpa using ih

private def Fixed (Γ : Ctx) (σ : Nat → Tm) := ∀ i, i < Γ.length → σ i = var i

private theorem Fixed.lifted {Γ : Ctx} {σ : Nat → Tm} {a : Tm} (h : Fixed Γ σ) :
    Fixed (a :: Γ) (up σ) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => rw [up, h i (by simpa using hi)]; rfl

private theorem Fixed.dim {Γ : Ctx} {σ : Nat → Tm} (h : Fixed Γ σ) :
    Fixed (Γ.map dwk) (dwk ∘ σ) := by
  intro i hi
  rw [Function.comp_apply,h i (by simpa using hi)]
  rfl

private theorem fixed_subst {Γ : Ctx} {t a : Tm} {σ : Nat → Tm}
    (h : HasType Γ t a) (e : Fixed Γ σ) : t.subst σ = t := by
  induction h generalizing σ with
  | var l => exact e _ l.in_range
  | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | sigma _ _ ia ib =>
    rw [subst,ia e,ib e.lifted]
  | app _ _ i j => rw [subst,i e,j e]
  | pair _ _ _ i k j => rw [subst,i e,j e,k e.lifted]
  | fst _ i | snd _ i | dapp _ i => rw [subst,i e]
  | line _ i | dlam _ i => rw [subst,i e.dim]
  | conv _ _ _ i _ => exact i e

namespace HasType
variable {t a : Tm} (h : HasType [] t a)
include h

theorem subst_closed (σ : Nat → Tm) : t.subst σ = t :=
  fixed_subst h (by intro i hi; cases hi)

theorem inst_closed (x : Tm) : t.inst x = t := h.subst_closed _

theorem wk_closed : t.wk = t := by
  rw [← subst_var t.wk, wk, subst_rename,h.subst_closed]

theorem inContext (Γ : Ctx) : HasType Γ t a := by
  obtain ⟨_,ha⟩ := h.valid .nil
  have k := h.rename (Δ := Γ) (ρ := Nat.succ) (by intro i b l; cases l)
  change HasType Γ t.wk a.wk at k
  rwa [h.wk_closed,ha.wk_closed] at k

end HasType
end Jihoo
