import Kernel.Rules

namespace Jihoo.Tm

variable (t x : Tm) (ρ τ : Nat → Nat) (σ δ : Nat → Tm)

variable (θ η : Nat → Dim) (r : Dim)

@[simp] theorem dsub_id : t.dsub Dim.var = t := by
  induction t <;> simp [dsub, *]

theorem dsub_dsub : (t.dsub θ).dsub η = t.dsub (Dim.subst η ∘ θ) := by
  induction t generalizing θ η <;> simp [dsub, Dim.subst_subst, Dim.up_comp, *]

theorem dsub_dinst :
    (t.dinst r).dsub θ = (t.dsub (Dim.up θ)).dinst (r.subst θ) := by
  unfold dinst
  rw [dsub_dsub, dsub_dsub, Dim.up_cons]
  congr 1; funext i
  cases i <;> simp [Dim.single, Dim.cons]

@[simp] theorem dinst_dwk : t.dwk.dinst r = t := by
  rw [dwk, dinst, dsub_dsub, Dim.single, Dim.shift_cons, dsub_id]

theorem dsub_dwk : t.dwk.dsub (Dim.up θ) = (t.dsub θ).dwk := by
  rw [dwk, dsub_dsub, dsub_dsub, Dim.shift_up]

theorem dsub_rename : (t.rename ρ).dsub θ = (t.dsub θ).rename ρ := by
  induction t generalizing θ ρ <;> simp [dsub, rename, *]

theorem rename_dinst : (t.dinst r).rename ρ = (t.rename ρ).dinst r :=
  (t.dsub_rename ρ (Dim.single r)).symm

theorem dsub_subst : (t.subst σ).dsub θ = (t.dsub θ).subst (dsub θ ∘ σ) := by
  have h (s : Nat → Tm) (u : Nat → Dim) : dsub u ∘ up s = up (dsub u ∘ s) := by
    funext i; cases i <;> simp [up, wk, dsub, dsub_rename]
  have e (s : Nat → Tm) (u : Nat → Dim) : dsub (Dim.up u) ∘ dwk ∘ s = dwk ∘ dsub u ∘ s := by
    funext i; exact dsub_dwk (s i) u
  induction t generalizing σ θ <;> simp [dsub, subst, *]

theorem subst_dinst : (t.dinst r).subst σ = (t.subst (dwk ∘ σ)).dinst r := by
  unfold dinst
  rw [dsub_subst]
  congr 1; funext i; exact (dinst_dwk _ _).symm

theorem dsub_inst : (t.inst x).dsub θ = (t.dsub θ).inst (x.dsub θ) := by
  unfold inst
  rw [dsub_subst]
  congr 1; funext i; cases i <;> rfl

@[simp] theorem subst_var : t.subst var = t := by
  have h : up var = var := by funext i; cases i <;> rfl
  have e : dwk ∘ var = var := by funext i; rfl
  induction t <;> simp [subst, *]

theorem rename_rename : (t.rename ρ).rename τ = t.rename (τ ∘ ρ) := by
  have h (r s : Nat → Nat) : lift s ∘ lift r = lift (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing ρ τ <;> simp [rename, *]

theorem subst_rename : (t.rename ρ).subst σ = t.subst (σ ∘ ρ) := by
  have h (r : Nat → Nat) (s : Nat → Tm) : up s ∘ lift r = up (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing ρ σ <;> simp [rename, subst, *] <;> rfl

theorem rename_subst : (t.subst σ).rename ρ = t.subst (rename ρ ∘ σ) := by
  have h (r : Nat → Nat) (s : Nat → Tm) : rename (lift r) ∘ up s = up (rename r ∘ s) := by
    funext i; cases i <;> simp [up, wk, rename, lift, rename_rename]; rfl
  have e (r : Nat → Nat) (s : Nat → Tm) : rename r ∘ dwk ∘ s = dwk ∘ rename r ∘ s := by
    funext i; exact (dsub_rename (s i) r _).symm
  induction t generalizing ρ σ <;> simp [rename, subst, *]

theorem subst_subst : (t.subst σ).subst δ = t.subst (subst δ ∘ σ) := by
  have h (r s : Nat → Tm) : subst (up r) ∘ up s = up (subst r ∘ s) := by
    funext i; cases i <;> simp [up, wk, subst, subst_rename, rename_subst]; rfl
  have e (r s : Nat → Tm) : subst (dwk ∘ r) ∘ dwk ∘ s = dwk ∘ subst r ∘ s := by
    funext i; exact (dsub_subst (s i) r _).symm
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
