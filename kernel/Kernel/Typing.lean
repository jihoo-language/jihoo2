import Kernel.Reduction

namespace Jihoo
open Tm

variable {Γ Δ : Ctx} {a b t u : Tm} {i j : Nat}

def Ren (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ {k c}, Lookup Γ k c → Lookup Δ (ρ k) (c.rename ρ)

theorem Ren.lifted {ρ} (r : Ren Γ Δ ρ) : Ren (a :: Γ) (a.rename ρ :: Δ) (lift ρ) := by
  intro k c h
  have eq (v : Tm) : v.wk.rename (lift ρ) = (v.rename ρ).wk := by
    simp only [wk, rename_rename]; rfl
  cases h with
  | here => rw [eq]; exact .here
  | there p => rw [eq]; exact .there (r p)

theorem HasType.rename (h : HasType Γ t a) {ρ} (r : Ren Γ Δ ρ) :
    HasType Δ (t.rename ρ) (a.rename ρ) := by
  induction h generalizing Δ ρ with
  | var l => exact .var (r l)
  | univ => exact .univ _
  | pi _ _ ia ib => exact .pi (ia r) (ib r.lifted)
  | lam _ _ ia it => exact .lam (ia r) (it r.lifted)
  | app _ _ ifn ix => rw [rename_inst]; exact .app (ifn r) (ix r)
  | sigma _ _ ia ib => exact .sigma (ia r) (ib r.lifted)
  | pair _ _ _ ix ib iy =>
    have hy := iy r
    rw [rename_inst] at hy
    exact .pair (ix r) (ib r.lifted) hy
  | fst _ ip => exact .fst (ip r)
  | snd _ ip => rw [rename_inst]; exact .snd (ip r)
  | conv _ c _ it ib => exact .conv (it r) (c.map _ fun p => p.rename ρ) (ib r)

theorem HasType.weaken (h : HasType Γ t a) : HasType (b :: Γ) t.wk a.wk :=
  h.rename (ρ := Nat.succ) fun l => .there l

def Sub (Γ Δ : Ctx) (σ : Nat → Tm) :=
  ∀ {k c}, Lookup Γ k c → HasType Δ (σ k) (c.subst σ)

theorem Sub.lifted {σ} (s : Sub Γ Δ σ) : Sub (a :: Γ) (a.subst σ :: Δ) (up σ) := by
  intro k c h
  have eq (v : Tm) : v.wk.subst (up σ) = (v.subst σ).wk := by
    simp only [wk, subst_rename, rename_subst]; rfl
  cases h with
  | here => rw [eq]; exact .var .here
  | there p => rw [eq]; exact (s p).weaken

theorem HasType.subst (h : HasType Γ t a) {σ} (s : Sub Γ Δ σ) :
    HasType Δ (t.subst σ) (a.subst σ) := by
  induction h generalizing Δ σ with
  | var l => exact s l
  | univ => exact .univ _
  | pi _ _ ia ib => exact .pi (ia s) (ib s.lifted)
  | lam _ _ ia it => exact .lam (ia s) (it s.lifted)
  | app _ _ ifn ix => rw [subst_inst]; exact .app (ifn s) (ix s)
  | sigma _ _ ia ib => exact .sigma (ia s) (ib s.lifted)
  | pair _ _ _ ix ib iy =>
    have hy := iy s
    rw [subst_inst] at hy
    exact .pair (ix s) (ib s.lifted) hy
  | fst _ ip => exact .fst (ip s)
  | snd _ ip => rw [subst_inst]; exact .snd (ip s)
  | conv _ c _ it ib =>
    exact .conv (it s) (c.map _ fun p => p.subst (fun _ => .refl _)) (ib s)

theorem HasType.inst (h : HasType (a :: Γ) t b) (x : HasType Γ u a) :
    HasType Γ (t.inst u) (b.inst u) := by
  apply h.subst
  intro k c v
  cases v with
  | here => rw [← Tm.inst, inst_wk]; exact x
  | there p => rw [← Tm.inst, inst_wk]; exact .var p

theorem HasType.changeDomain (h : HasType (a :: Γ) t b)
    (ha : HasType Γ a (.univ i)) (c : Conv a u) : HasType (u :: Γ) t b := by
  have s : Sub (a :: Γ) (u :: Γ) Tm.var := by
    intro k ty v
    rw [subst_var]
    cases v with
    | here => exact .conv (.var .here) (c.symm.map wk fun p => p.rename _) ha.weaken
    | there p => exact .var (.there p)
  simpa using h.subst s

theorem HasType.pi_inv (h : HasType Γ (.pi a b) t) :
    ∃ i j, HasType Γ a (.univ i) ∧ HasType (a :: Γ) b (.univ j) := by
  generalize e : Tm.pi a b = p at h
  induction h with
  | pi ha hb => cases e; exact ⟨_, _, ha, hb⟩
  | conv _ _ _ ih _ => exact ih e
  | _ => cases e

theorem HasType.sigma_inv (h : HasType Γ (.sigma a b) t) :
    ∃ i j, HasType Γ a (.univ i) ∧ HasType (a :: Γ) b (.univ j) := by
  generalize e : Tm.sigma a b = p at h
  induction h with
  | sigma ha hb => cases e; exact ⟨_, _, ha, hb⟩
  | conv _ _ _ ih _ => exact ih e
  | _ => cases e

theorem Lookup.valid (h : Lookup Γ i a) (wf : WellFormed Γ) :
    ∃ l, HasType Γ a (.univ l) := by
  induction h with
  | here => cases wf with | cons _ ha => exact ⟨_, ha.weaken⟩
  | there _ ih =>
    cases wf with
    | cons prev _ =>
      obtain ⟨_, ha⟩ := ih prev
      exact ⟨_, ha.weaken⟩

theorem HasType.valid (h : HasType Γ t a) (wf : WellFormed Γ) :
    ∃ i, HasType Γ a (.univ i) := by
  induction h with
  | var l => exact l.valid wf
  | univ | pi | sigma => exact ⟨_, .univ _⟩
  | lam ha _ _ ib =>
    obtain ⟨_, hb⟩ := ib (.cons wf ha)
    exact ⟨_, .pi ha hb⟩
  | app _ hx ifn _ =>
    obtain ⟨_, hp⟩ := ifn wf
    obtain ⟨_, _, _, hb⟩ := hp.pi_inv
    exact ⟨_, hb.inst hx⟩
  | pair _ hb _ ix _ _ =>
    obtain ⟨_, ha⟩ := ix wf
    exact ⟨_, .sigma ha hb⟩
  | fst _ ip =>
    obtain ⟨_, hs⟩ := ip wf
    obtain ⟨_, _, ha, _⟩ := hs.sigma_inv
    exact ⟨_, ha⟩
  | snd hp ip =>
    obtain ⟨_, hs⟩ := ip wf
    obtain ⟨_, _, _, hb⟩ := hs.sigma_inv
    exact ⟨_, hb.inst (.fst hp)⟩
  | conv _ _ hb => exact ⟨_, hb⟩

end Jihoo
