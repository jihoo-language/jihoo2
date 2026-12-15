import Kernel.Reduction

namespace Jihoo
open Tm

variable {Γ Δ : Ctx} {a b t u : Tm} {i j : Nat}

theorem Lookup.dsub (h : Lookup Γ i a) (θ : Nat → Dim) :
    Lookup (Γ.map (Tm.dsub θ)) i (a.dsub θ) := by
  induction h with
  | here => rw [wk, dsub_rename]; exact .here
  | there _ ih => rw [wk, dsub_rename]; exact .there ih

theorem Lookup.dsub_inv {θ : Nat → Dim} (h : Lookup (Γ.map (Tm.dsub θ)) i b) :
    ∃ a, Lookup Γ i a ∧ b = a.dsub θ := by
  induction Γ generalizing i b with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons] at h
    cases h with
    | here => exact ⟨_, .here, (dsub_rename x Nat.succ θ).symm⟩
    | there l =>
      obtain ⟨_, p, rfl⟩ := ih l
      exact ⟨_, .there p, (dsub_rename _ Nat.succ θ).symm⟩

private theorem lift_map (Γ : Ctx) (θ : Nat → Dim) :
    (Γ.map dwk).map (dsub (Dim.up θ)) = (Γ.map (dsub θ)).map dwk := by
  simp only [List.map_map]
  congr 1; funext t; exact dsub_dwk t θ

theorem HasType.dsub (h : HasType Γ t a) (θ : Nat → Dim) :
    HasType (Γ.map (Tm.dsub θ)) (t.dsub θ) (a.dsub θ) := by
  induction h generalizing θ with
  | var l => exact .var (l.dsub θ)
  | univ => exact .univ _
  | pi _ _ ia ib => exact .pi (ia θ) (ib θ)
  | lam _ _ ia it => exact .lam (ia θ) (it θ)
  | app _ _ ifn ix => rw [dsub_inst]; exact .app (ifn θ) (ix θ)
  | sigma _ _ ia ib => exact .sigma (ia θ) (ib θ)
  | pair _ _ _ ix ib iy =>
    have hy := iy θ
    rw [dsub_inst] at hy
    exact .pair (ix θ) (ib θ) hy
  | fst _ ip => exact .fst (ip θ)
  | snd _ ip => rw [dsub_inst]; exact .snd (ip θ)
  | line _ ib =>
    have b := ib (Dim.up θ)
    rw [lift_map] at b
    exact .line b
  | dlam _ it =>
    have body := it (Dim.up θ)
    rw [lift_map] at body
    exact .dlam body
  | dapp _ ip => rw [dsub_dinst]; exact .dapp (ip θ)
  | conv _ c _ it ib => exact .conv (it θ) (c.dsub θ) (ib θ)

theorem HasType.dinst (h : HasType (Γ.map dwk) t a) (r : Dim) :
    HasType Γ (t.dinst r) (a.dinst r) := by
  have e : Tm.dsub (Dim.single r) ∘ dwk = id := by funext x; exact dinst_dwk x r
  have ht := h.dsub (Dim.single r)
  rw [List.map_map, e, List.map_id] at ht
  exact ht

theorem WellFormed.dsub (h : WellFormed Γ) (θ : Nat → Dim) : WellFormed (Γ.map (Tm.dsub θ)) := by
  induction h with
  | nil => exact .nil
  | cons _ ha ih => exact ih.cons (ha.dsub θ)

def Ren (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ {k c}, Lookup Γ k c → Lookup Δ (ρ k) (c.rename ρ)

theorem Ren.lifted {ρ} (r : Ren Γ Δ ρ) : Ren (a :: Γ) (a.rename ρ :: Δ) (lift ρ) := by
  intro k c h
  have eq (v : Tm) : v.wk.rename (lift ρ) = (v.rename ρ).wk := by
    simp only [wk, rename_rename]; rfl
  cases h with
  | here => rw [eq]; exact .here
  | there p => rw [eq]; exact .there (r p)

theorem Ren.dim {ρ} (r : Ren Γ Δ ρ) : Ren (Γ.map dwk) (Δ.map dwk) ρ := by
  intro k c h
  obtain ⟨_, l, rfl⟩ := h.dsub_inv
  rw [← dsub_rename]
  exact (r l).dsub _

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
  | line _ ib => exact .line (ib r.dim)
  | dlam _ it => exact .dlam (it r.dim)
  | dapp _ ip => rw [rename_dinst]; exact .dapp (ip r)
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

theorem Sub.dim {σ} (s : Sub Γ Δ σ) : Sub (Γ.map dwk) (Δ.map dwk) (dwk ∘ σ) := by
  intro k c h
  obtain ⟨_, l, rfl⟩ := h.dsub_inv
  rw [← dsub_subst]
  exact (s l).dsub _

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
  | line _ ib => exact .line (ib s.dim)
  | dlam _ it => exact .dlam (it s.dim)
  | dapp _ ip => rw [subst_dinst]; exact .dapp (ip s)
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

theorem HasType.line_inv (h : HasType Γ (.line a) t) :
    ∃ i, HasType (Γ.map dwk) a (.univ i) := by
  generalize e : Tm.line a = p at h
  induction h with
  | line ha => cases e; exact ⟨_, ha⟩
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
  | univ | pi | sigma | line => exact ⟨_, .univ _⟩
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
  | dlam _ it =>
    obtain ⟨_, ha⟩ := it (wf.dsub Dim.shift)
    exact ⟨_, .line ha⟩
  | dapp _ ip =>
    obtain ⟨_, hl⟩ := ip wf
    obtain ⟨_, ha⟩ := hl.line_inv
    exact ⟨_, ha.dinst _⟩
  | conv _ _ hb => exact ⟨_, hb⟩

end Jihoo
