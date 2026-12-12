import Kernel

namespace FVDD

-- The seven typing rules, independent of how the checker propagates errors
-- and selects a result. Substitution and freshness are syntactic conditions.
inductive Derives : Ctx → Term → Ty → Prop where
  | hyp {g t} : member g t → Derives g (.Hyp t) t
  | lam {g a b p} : Derives (.Bind a g) p b → Derives g (.Lam a p) (.Arrow a b)
  | app {g a b f p} : Derives g f (.Arrow a b) → Derives g p a → Derives g (.App f p) b
  | abs {g x b p} : independent g x → Derives g p b → Derives g (.Abs x p) (.Pi x b)
  | inst {g x b f e} : Derives g f (.Pi x b) → safe_subst b x e →
      Derives g (.Inst f e) (subst b x e)
  | refl {g e} : Derives g (.Refl e) (.EqNat e e)
  | transport {g x t a b eq p} : Derives g eq (.EqNat a b) → safe_subst t x a →
      safe_subst t x b → Derives g p (subst t x a) →
      Derives g (.Transport x t eq p) (subst t x b)

theorem Derives.infers {g p t} (d : Derives g p t) : infer g p = some t := by
  induction d <;> simp_all [infer, arrow, apply, generalize, specialize, FVDD.transport]

theorem infer_derives (p : Term) (g : Ctx) (t : Ty) (h : infer g p = some t) :
    Derives g p t := by
  induction p generalizing g t with
  | Hyp a =>
    simp [infer] at h
    obtain ⟨ha, rfl⟩ := h
    exact .hyp ha
  | Lam a b ih =>
    simp only [infer, arrow] at h
    split at h
    · next u hu =>
        cases h
        exact .lam (ih _ _ hu)
    · contradiction
  | App f a hf ha =>
    simp only [infer, apply] at h
    split at h
    · next u v hv =>
        simp at h
        obtain ⟨hu, rfl⟩ := h
        exact .app (hf _ _ hv) (ha _ _ hu)
    · contradiction
  | Abs x b ih =>
    simp only [infer, generalize] at h
    split at h
    · next u hu =>
        simp at h
        obtain ⟨hx, rfl⟩ := h
        exact .abs hx (ih _ _ hu)
    · contradiction
  | Inst f e ih =>
    simp only [infer, specialize] at h
    split at h
    · next x b hf =>
        simp at h
        obtain ⟨hs, rfl⟩ := h
        exact .inst (ih _ _ hf) hs
    · contradiction
  | Refl e =>
    simp [infer] at h
    subst t
    exact .refl
  | Transport x motive eq a he ha =>
    simp only [infer, transport] at h
    split at h
    · next l r hlr =>
        simp at h
        obtain ⟨⟨⟨hl, hr⟩, hp⟩, rfl⟩ := h
        exact .transport (he _ _ hlr) hl hr (ha _ _ hp)
    · contradiction

theorem check_iff (g : Ctx) (p : Term) (t : Ty) : check g p t = true ↔ Derives g p t := by
  simp only [check, decide_eq_true_eq]
  exact ⟨infer_derives p g t, Derives.infers⟩

end FVDD
