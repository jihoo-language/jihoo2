import Kernel.Substitution

namespace Jihoo
open Tm

variable {a b t u v w : Tm}

@[refl] theorem Par.refl (t : Tm) : Par t t := by
  induction t <;> constructor <;> assumption

theorem Par.rename (h : Par t u) (ρ : Nat → Nat) : Par (t.rename ρ) (u.rename ρ) := by
  induction h generalizing ρ <;> simp only [Tm.rename, rename_inst, rename_dinst]
  case dbeta _ ib => exact .dbeta (ib ρ)
  case beta _ _ ib ix => exact .beta (ib (lift ρ)) (ix ρ)
  case first ix => exact .first (ix ρ)
  case second iy => exact .second (iy ρ)
  all_goals constructor <;> apply_assumption

theorem Par.dsub (h : Par t u) (θ : Nat → Dim) : Par (t.dsub θ) (u.dsub θ) := by
  induction h generalizing θ <;> simp only [Tm.dsub, dsub_inst, dsub_dinst]
  case dbeta _ ib => exact .dbeta (ib (Dim.up θ))
  case beta _ _ ib ix => exact .beta (ib θ) (ix θ)
  case first ix => exact .first (ix θ)
  case second iy => exact .second (iy θ)
  all_goals constructor <;> apply_assumption

theorem Par.subst (h : Par t u) {σ δ : Nat → Tm} (r : ∀ i, Par (σ i) (δ i)) :
    Par (t.subst σ) (u.subst δ) := by
  have under {s d : Nat → Tm} (eq : ∀ i, Par (s i) (d i)) (i) : Par (up s i) (up d i) := by
    cases i with
    | zero => exact .var 0
    | succ j => exact (eq j).rename Nat.succ
  induction h generalizing σ δ <;> simp only [Tm.subst, subst_inst, subst_dinst]
  case dbeta _ ib => exact .dbeta (ib fun i => (r i).dsub Dim.shift)
  case dlam _ ib => exact .dlam (ib fun i => (r i).dsub Dim.shift)
  case line _ ib => exact .line (ib fun i => (r i).dsub Dim.shift)
  case var i => exact r i
  case beta hb hx ihb ihx => exact .beta (ihb (under r)) (ihx r)
  case first ih => exact .first (ih r)
  case second ih => exact .second (ih r)
  all_goals constructor <;> apply_assumption <;> first | exact r | exact under r

theorem Par.inst (h : Par t u) (r : Par a b) : Par (t.inst a) (u.inst b) := by
  apply h.subst
  intro i; cases i with
  | zero => exact r
  | succ j => exact .var j

/-- Complete development contracts precisely the original redexes.
    It provides a common successor for any two parallel steps. -/
def Tm.dev : Tm → Tm
  | .var i => .var i
  | .univ l => .univ l
  | .pi a b => .pi a.dev b.dev
  | .lam a b => .lam a.dev b.dev
  | .app (.lam _ b) x => b.dev.inst x.dev
  | .app f x => .app f.dev x.dev
  | .sigma a b => .sigma a.dev b.dev
  | .pair x y b => .pair x.dev y.dev b.dev
  | .fst (.pair x _ _) => x.dev
  | .fst p => .fst p.dev
  | .snd (.pair _ y _) => y.dev
  | .snd p => .snd p.dev
  | .line a => .line a.dev
  | .dlam t => .dlam t.dev
  | .dapp (.dlam t) r => t.dev.dinst r
  | .dapp p r => .dapp p.dev r

theorem Par.triangle (h : Par t u) : Par u t.dev := by
  induction h with
  | @app f f' x x' hf _ ih ix =>
    cases f <;> simp only [dev] at * <;> try exact .app ih ix
    cases hf; cases ih with | lam _ ib => exact .beta ib ix
  | @fst p p' hp ih =>
    cases p <;> simp only [dev] at * <;> try exact .fst ih
    cases hp; cases ih with | pair ix _ _ => exact .first ix
  | @snd p p' hp ih =>
    cases p <;> simp only [dev] at * <;> try exact .snd ih
    cases hp; cases ih with | pair _ iy _ => exact .second iy
  | @dapp p p' r hp ih =>
    cases p <;> simp only [dev] at * <;> try exact .dapp ih
    cases hp; cases ih with | dlam ib => exact .dbeta ib
  | dbeta _ ib => exact ib.dsub _
  | beta _ _ ib ix => exact ib.inst ix
  | first _ ih | second _ ih => exact ih
  | _ => simp only [dev]; constructor <;> assumption

theorem Par.steps (h : Par t u) : Steps t u := .step h (.refl _)

theorem Steps.trans (h : Steps t u) (r : Steps u v) : Steps t v := by
  induction h with
  | refl => exact r
  | step p _ ih => exact .step p (ih r)

theorem Steps.map (h : Steps t u) (f : Tm → Tm)
    (p : ∀ {x y}, Par x y → Par (f x) (f y)) : Steps (f t) (f u) := by
  induction h with
  | refl => exact .refl _
  | step q _ ih => exact .step (p q) ih

theorem Steps.strip (h : Steps t u) (r : Par t v) : ∃ w, Par u w ∧ Steps v w := by
  induction h generalizing v with
  | refl => exact ⟨_, r, .refl _⟩
  | step p _ ih =>
    obtain ⟨w, hw, hr⟩ := ih p.triangle
    exact ⟨w, hw, .step r.triangle hr⟩

theorem Steps.confluent (h : Steps t u) (r : Steps t v) : Conv u v := by
  induction h generalizing v with
  | refl => exact ⟨_, r, .refl _⟩
  | step p _ ih =>
    obtain ⟨_, q, s⟩ := r.strip p
    obtain ⟨_, l, m⟩ := ih s
    exact ⟨_, l, .step q m⟩

theorem Steps.conv (h : Steps t u) : Conv t u := ⟨u, h, .refl _⟩

@[refl] theorem Conv.refl (t : Tm) : Conv t t := (Steps.refl t).conv
@[symm] theorem Conv.symm (h : Conv t u) : Conv u t := by
  obtain ⟨_, l, r⟩ := h
  exact ⟨_, r, l⟩

theorem Conv.trans (h : Conv t u) (r : Conv u v) : Conv t v := by
  obtain ⟨_, ht, hu⟩ := h
  obtain ⟨_, ku, kv⟩ := r
  obtain ⟨_, l, m⟩ := hu.confluent ku
  exact ⟨_, ht.trans l, kv.trans m⟩

theorem Conv.map (h : Conv t u) (f : Tm → Tm)
    (p : ∀ {x y}, Par x y → Par (f x) (f y)) : Conv (f t) (f u) := by
  obtain ⟨_, l, r⟩ := h
  exact ⟨_, l.map f p, r.map f p⟩

theorem Conv.inst (h : Conv t u) (r : Conv a b) : Conv (t.inst a) (u.inst b) :=
  (h.map (·.inst a) fun p => p.inst (.refl a)).trans
    (r.map (u.inst ·) fun p => (Par.refl u).inst p)

theorem Conv.dsub (h : Conv t u) (θ : Nat → Dim) : Conv (t.dsub θ) (u.dsub θ) :=
  h.map _ fun p => p.dsub θ

theorem Conv.dinst (h : Conv t u) (r : Dim) : Conv (t.dinst r) (u.dinst r) :=
  h.dsub _

theorem Conv.line (h : Conv t u) : Conv (.line t) (.line u) := h.map _ Par.line

theorem Conv.pi (h : Conv t u) (r : Conv a b) : Conv (.pi t a) (.pi u b) :=
  (h.map (.pi · a) fun p => .pi p (.refl a)).trans
    (r.map (.pi u ·) fun p => .pi (.refl u) p)

theorem Conv.sigma (h : Conv t u) (r : Conv a b) : Conv (.sigma t a) (.sigma u b) :=
  (h.map (.sigma · a) fun p => .sigma p (.refl a)).trans
    (r.map (.sigma u ·) fun p => .sigma (.refl u) p)

theorem Steps.line_inv (h : Steps (.line a) t) :
    ∃ x, t = .line x ∧ Steps a x := by
  generalize e : Tm.line a = p at h
  induction h generalizing a with
  | refl => exact ⟨_, e.symm, .refl _⟩
  | step q _ ih =>
    subst_vars
    cases q with
    | line l =>
      obtain ⟨_, eq, hx⟩ := ih rfl
      exact ⟨_, eq, .step l hx⟩

theorem Conv.line_inv (h : Conv (.line t) (.line u)) : Conv t u := by
  obtain ⟨_, l, r⟩ := h
  obtain ⟨_, rfl, ha⟩ := l.line_inv
  obtain ⟨_, eq, hx⟩ := r.line_inv
  cases eq
  exact ⟨_, ha, hx⟩

theorem Steps.pi_inv (h : Steps (.pi a b) t) :
    ∃ x y, t = .pi x y ∧ Steps a x ∧ Steps b y := by
  generalize e : Tm.pi a b = p at h
  induction h generalizing a b with
  | refl => exact ⟨_, _, e.symm, .refl _, .refl _⟩
  | step q _ ih =>
    subst_vars
    cases q with
    | pi l r =>
      obtain ⟨_, _, eq, hx, hy⟩ := ih rfl
      exact ⟨_, _, eq, .step l hx, .step r hy⟩

theorem Steps.sigma_inv (h : Steps (.sigma a b) t) :
    ∃ x y, t = .sigma x y ∧ Steps a x ∧ Steps b y := by
  generalize e : Tm.sigma a b = p at h
  induction h generalizing a b with
  | refl => exact ⟨_, _, e.symm, .refl _, .refl _⟩
  | step q _ ih =>
    subst_vars
    cases q with
    | sigma l r =>
      obtain ⟨_, _, eq, hx, hy⟩ := ih rfl
      exact ⟨_, _, eq, .step l hx, .step r hy⟩

theorem Conv.pi_inv (h : Conv (.pi a b) (.pi t u)) : Conv a t ∧ Conv b u := by
  obtain ⟨_, l, r⟩ := h
  obtain ⟨_, _, rfl, ha, hb⟩ := l.pi_inv
  obtain ⟨_, _, eq, hx, hy⟩ := r.pi_inv
  cases eq
  exact ⟨⟨_, ha, hx⟩, ⟨_, hb, hy⟩⟩

theorem Conv.sigma_inv (h : Conv (.sigma a b) (.sigma t u)) : Conv a t ∧ Conv b u := by
  obtain ⟨_, l, r⟩ := h
  obtain ⟨_, _, rfl, ha, hb⟩ := l.sigma_inv
  obtain ⟨_, _, eq, hx, hy⟩ := r.sigma_inv
  cases eq
  exact ⟨⟨_, ha, hx⟩, ⟨_, hb, hy⟩⟩

variable {i j : Nat}

theorem Steps.univ_inv (h : Steps (.univ i) t) : t = .univ i := by
  generalize e : Tm.univ i = u at h
  induction h with
  | refl => rfl
  | step p _ ih => subst_vars; cases p; exact ih rfl

theorem Conv.univ_inv (h : Conv (.univ i) (.univ j)) : i = j := by
  obtain ⟨_, l, r⟩ := h
  exact Tm.univ.inj (l.univ_inv.symm.trans r.univ_inv)

end Jihoo
