import Kernel.Compute

namespace Jihoo
open Tm

variable {a b t u v : Tm}

theorem Tm.normal_halt (h : t.normal) : headStep t = none := by
  induction t with
  | app _ _ ih _ =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at h
    exact app_halt.mpr ⟨ih h.1.2, h.1.1⟩
  | fst _ ih =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at h
    exact fst_halt.mpr ⟨ih h.2, h.1⟩
  | snd _ ih =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at h
    exact snd_halt.mpr ⟨ih h.2, h.1⟩
  | dapp _ _ ih =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at h
    exact dapp_halt.mpr ⟨ih h.2, h.1⟩
  | _ => rfl

def Normalizes (t : Tm) := ∃ v, Steps t v ∧ v.normal

/-- A neutral normal form stays stuck when applied or projected. -/
def Neutral (t : Tm) :=
  ∃ v, Steps t v ∧ v.normal ∧ (v.head = .index ∨ v.head = .elimination)

theorem Conv.toNormal (h : Conv t u) (q : Steps t v) (d : v.normal) : Steps u v := by
  obtain ⟨w, l, r⟩ := h.symm.trans q.conv
  exact r.normal d ▸ l

theorem Normalizes.conv (h : Normalizes t) (e : Conv t u) : Normalizes u := by
  obtain ⟨_, q, d⟩ := h
  exact ⟨_, e.toNormal q d, d⟩

theorem Neutral.conv (h : Neutral t) (e : Conv t u) : Neutral u := by
  obtain ⟨_, q, d, k⟩ := h
  exact ⟨_, e.toNormal q d, d, k⟩

theorem Neutral.head (h : Neutral t) (halt : headStep t = none) :
    t.head = .index ∨ t.head = .elimination := by
  obtain ⟨_, q, _, k⟩ := h
  rwa [q.head halt]

theorem Neutral.normalizes (h : Neutral t) : Normalizes t := by
  obtain ⟨_, q, d, _⟩ := h
  exact ⟨_, q, d⟩

theorem Neutral.var (i : Nat) : Neutral (.var i) := ⟨_, .refl _, rfl, .inl rfl⟩

theorem Neutral.app (hf : Neutral t) (hx : Normalizes u) : Neutral (.app t u) := by
  obtain ⟨f, p, df, k⟩ := hf
  obtain ⟨x, q, dx⟩ := hx
  refine ⟨.app f x, (p.map (.app · u) fun h => .app h (.refl _)).trans
    (q.map (.app f ·) fun h => .app (.refl _) h), ?_, .inr rfl⟩
  cases k <;> simp [normal, *]

theorem Neutral.fst (h : Neutral t) : Neutral (.fst t) := by
  obtain ⟨p, q, d, k⟩ := h
  refine ⟨.fst p, q.map Tm.fst Par.fst, ?_, .inr rfl⟩
  cases k <;> simp [normal, *]

theorem Neutral.snd (h : Neutral t) : Neutral (.snd t) := by
  obtain ⟨p, q, d, k⟩ := h
  refine ⟨.snd p, q.map Tm.snd Par.snd, ?_, .inr rfl⟩
  cases k <;> simp [normal, *]

theorem Neutral.dapp (h : Neutral t) (r : Dim) : Neutral (.dapp t r) := by
  obtain ⟨p, q, d, k⟩ := h
  refine ⟨.dapp p r, q.map (.dapp · r) Par.dapp, ?_, .inr rfl⟩
  cases k <;> simp [normal, *]

theorem Normalizes.line (h : Normalizes a) : Normalizes (.line a) := by
  obtain ⟨u, q, d⟩ := h
  exact ⟨.line u, q.map Tm.line Par.line, d⟩

theorem Normalizes.dlam (h : Normalizes t) : Normalizes (.dlam t) := by
  obtain ⟨u, q, d⟩ := h
  exact ⟨.dlam u, q.map Tm.dlam Par.dlam, d⟩

theorem Normalizes.pi (ha : Normalizes a) (hb : Normalizes b) : Normalizes (.pi a b) := by
  obtain ⟨x, p, dx⟩ := ha
  obtain ⟨y, q, dy⟩ := hb
  exact ⟨.pi x y, (p.map (.pi · b) fun h => .pi h (.refl _)).trans
    (q.map (.pi x ·) fun h => .pi (.refl _) h), by simp [normal, dx, dy]⟩

theorem Normalizes.lam (ha : Normalizes a) (hb : Normalizes b) : Normalizes (.lam a b) := by
  obtain ⟨x, p, dx⟩ := ha
  obtain ⟨y, q, dy⟩ := hb
  exact ⟨.lam x y, (p.map (.lam · b) fun h => .lam h (.refl _)).trans
    (q.map (.lam x ·) fun h => .lam (.refl _) h), by simp [normal, dx, dy]⟩

theorem Normalizes.sigma (ha : Normalizes a) (hb : Normalizes b) : Normalizes (.sigma a b) := by
  obtain ⟨x, p, dx⟩ := ha
  obtain ⟨y, q, dy⟩ := hb
  exact ⟨.sigma x y, (p.map (.sigma · b) fun h => .sigma h (.refl _)).trans
    (q.map (.sigma x ·) fun h => .sigma (.refl _) h), by simp [normal, dx, dy]⟩

theorem Normalizes.pair (hx : Normalizes t) (hy : Normalizes u) (hb : Normalizes b) :
    Normalizes (.pair t u b) := by
  obtain ⟨x, p, dx⟩ := hx
  obtain ⟨y, q, dy⟩ := hy
  obtain ⟨z, r, dz⟩ := hb
  exact ⟨.pair x y z, (p.map (.pair · u b) fun h => .pair h (.refl _) (.refl _)).trans
    ((q.map (.pair x · b) fun h => .pair (.refl _) h (.refl _)).trans
     (r.map (.pair x y ·) fun h => .pair (.refl _) (.refl _) h)), by simp [normal, dx, dy, dz]⟩

@[simp] theorem Tm.head_rename (ρ : Nat → Nat) : (t.rename ρ).head = t.head := by
  cases t <;> rfl

theorem Tm.normal_rename (ρ : Nat → Nat) : (t.rename ρ).normal = t.normal := by
  induction t generalizing ρ <;> simp [normal, rename, *]

theorem Normalizes.rename (h : Normalizes t) (ρ : Nat → Nat) : Normalizes (t.rename ρ) := by
  obtain ⟨v, q, d⟩ := h
  exact ⟨v.rename ρ, q.map (Tm.rename ρ) (fun p => p.rename ρ), by rwa [normal_rename]⟩

/-- A strict upper bound on the free indices of a term. -/
private def width : Tm → Nat
  | .var i => i+1
  | .univ _ => 0
  | .pi a b | .sigma a b | .lam a b | .app a b => max (width a) (width b)
  | .pair x y b => max (max (width x) (width y)) (width b)
  | .fst p | .snd p | .line p | .dlam p | .dapp p _ => width p

private theorem agree {σ δ : Nat → Tm} (h : ∀ i, i < width t → σ i = δ i) :
    t.subst σ = t.subst δ := by
  have liftEq {s d : Nat → Tm} {n : Nat} (r : ∀ i, i < n → s i = d i) :
      ∀ i, i < n → up s i = up d i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [up, r i (by omega)]
  induction t generalizing σ δ <;> simp only [width] at h <;> simp only [subst]
  case var i => exact h i (Nat.lt_succ_self i)
  case line ih =>
    congr 1; apply ih
    intro i l; exact congrArg dwk (h i l)
  case dlam ih =>
    congr 1; apply ih
    intro i l; exact congrArg dwk (h i l)
  all_goals
    congr 1 <;> apply_assumption <;>
      first | (intro i hi; apply h; omega) | (apply liftEq; intro i hi; apply h; omega)

/-- Open a binder at a fresh index. Renaming the index back to zero
    recovers a normal form for the body in its original context. -/
theorem Normalizes.under (h : ∀ i, Normalizes (t.inst (.var i))) : Normalizes t := by
  let ρ := fun i => if i = width t then 0 else i+1
  have hn := (h (width t)).rename ρ
  unfold inst at hn
  rw [rename_subst] at hn
  have e : t.subst (Tm.rename ρ ∘ single (.var (width t))) = t.subst Tm.var := by
    apply agree
    intro i hi
    cases i with
    | zero => simp [single, Tm.rename, ρ]
    | succ i => simp [single, Tm.rename, ρ, show i ≠ width t by omega]
  rwa [e, subst_var] at hn

@[simp] theorem Tm.head_dsub (θ : Nat → Dim) : (t.dsub θ).head = t.head := by
  cases t <;> rfl

theorem Tm.normal_dsub (θ : Nat → Dim) : (t.dsub θ).normal = t.normal := by
  induction t generalizing θ <;> simp [normal, dsub, *]

theorem Normalizes.dsub (h : Normalizes t) (θ : Nat → Dim) : Normalizes (t.dsub θ) := by
  obtain ⟨v, p, d⟩ := h
  exact ⟨v.dsub θ, p.map (Tm.dsub θ) (fun q => q.dsub θ), by rwa [normal_dsub]⟩

/-- Number of free interval slots required by a term. -/
def Tm.dimensions : Tm → Nat
  | .var _ | .univ _ => 0
  | .pi a b | .lam a b | .sigma a b | .app a b => max a.dimensions b.dimensions
  | .pair x y b => max (max x.dimensions y.dimensions) b.dimensions
  | .fst p | .snd p => p.dimensions
  | .line a | .dlam a => a.dimensions - 1
  | .dapp p r => max p.dimensions r.width

theorem Tm.dsub_agree {θ η : Nat → Dim} (h : ∀ i, i < t.dimensions → θ i = η i) :
    t.dsub θ = t.dsub η := by
  have liftEq {s d : Nat → Dim} {n : Nat} (r : ∀ i, i < n-1 → s i = d i) :
      ∀ i, i < n → Dim.up s i = Dim.up d i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [Dim.up, r i (by omega)]
  induction t generalizing θ η <;> simp only [dimensions] at h <;> simp only [dsub]
  all_goals
    congr 1 <;> first
      | apply Dim.agree; intro i hi; apply h; omega
      | apply_assumption; apply liftEq; exact h
      | apply_assumption; intro i hi; apply h; omega

theorem Normalizes.dim_under (h : ∀ i, Normalizes (t.dinst (.var i))) : Normalizes t := by
  let θ := fun i => Dim.var (if i = t.dimensions then 0 else i+1)
  have hn := (h t.dimensions).dsub θ
  unfold dinst at hn
  rw [dsub_dsub] at hn
  have e : t.dsub (Dim.subst θ ∘ Dim.single (.var t.dimensions)) = t.dsub Dim.var := by
    apply dsub_agree
    intro i hi
    cases i with
    | zero => simp [Dim.single, Dim.cons, θ]
    | succ i => simp [Dim.single, Dim.cons, θ, show i ≠ t.dimensions by omega]
  rwa [e, dsub_id] at hn

end Jihoo
