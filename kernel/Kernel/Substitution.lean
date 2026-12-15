import Kernel.Rules

namespace Jihoo.Tm

variable (t x : Tm) (ρ τ : Nat → Nat) (σ δ : Nat → Tm)

@[simp] theorem subst_var : t.subst var = t := by
  have h : up var = var := by funext i; cases i <;> rfl
  induction t <;> simp [subst, *]

theorem rename_rename : (t.rename ρ).rename τ = t.rename (τ ∘ ρ) := by
  have h (r s : Nat → Nat) : lift s ∘ lift r = lift (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing ρ τ <;> simp [rename, *]

theorem subst_rename : (t.rename ρ).subst σ = t.subst (σ ∘ ρ) := by
  have h (r : Nat → Nat) (s : Nat → Tm) : up s ∘ lift r = up (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing ρ σ <;> simp [rename, subst, *]

theorem rename_subst : (t.subst σ).rename ρ = t.subst (rename ρ ∘ σ) := by
  have h (r : Nat → Nat) (s : Nat → Tm) : rename (lift r) ∘ up s = up (rename r ∘ s) := by
    funext i; cases i <;> simp [up, wk, rename, lift, rename_rename]; rfl
  induction t generalizing ρ σ <;> simp [rename, subst, *]

theorem subst_subst : (t.subst σ).subst δ = t.subst (subst δ ∘ σ) := by
  have h (r s : Nat → Tm) : subst (up r) ∘ up s = up (subst r ∘ s) := by
    funext i; cases i <;> simp [up, wk, subst, subst_rename, rename_subst]; rfl
  induction t generalizing σ δ <;> simp [subst, *]

@[simp] theorem inst_wk : t.wk.inst x = t := by
  unfold inst wk
  rw [subst_rename]
  exact subst_var t

theorem rename_inst : (t.inst x).rename ρ = (t.rename (lift ρ)).inst (x.rename ρ) := by
  unfold inst
  rw [rename_subst, subst_rename]
  congr 1; funext i; cases i <;> rfl

theorem subst_inst : (t.inst x).subst σ = (t.subst (up σ)).inst (x.subst σ) := by
  unfold inst
  rw [subst_subst, subst_subst]
  congr 1; funext i; cases i with
  | zero => rfl
  | succ i => exact (inst_wk (σ i) (x.subst σ)).symm

end Jihoo.Tm
