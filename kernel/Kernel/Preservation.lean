import Kernel.Typing

namespace Jihoo
open Tm

variable {Γ : Ctx} {a b t u x y : Tm}

theorem HasType.lam_inv (h : HasType Γ (.lam a t) u) :
    ∃ i b, HasType Γ a (.univ i) ∧ HasType (a :: Γ) t b ∧ Conv (.pi a b) u := by
  generalize e : Tm.lam a t = p at h
  induction h with
  | lam ha ht => cases e; exact ⟨_, _, ha, ht, .refl _⟩
  | conv _ c _ ih _ =>
    obtain ⟨_, _, ha, ht, r⟩ := ih e
    exact ⟨_, _, ha, ht, r.trans c⟩
  | _ => cases e

theorem HasType.pair_inv (h : HasType Γ (.pair x y b) u) :
    ∃ a, HasType Γ x a ∧ HasType Γ y (b.inst x) ∧ Conv (.sigma a b) u := by
  generalize e : Tm.pair x y b = p at h
  induction h with
  | pair hx _ hy => cases e; exact ⟨_, hx, hy, .refl _⟩
  | conv _ c _ ih _ =>
    obtain ⟨_, hx, hy, r⟩ := ih e
    exact ⟨_, hx, hy, r.trans c⟩
  | _ => cases e

theorem HasType.dlam_inv (h : HasType Γ (.dlam t) u) :
    ∃ a, HasType (Γ.map dwk) t a ∧ Conv (.line a) u := by
  generalize e : Tm.dlam t = p at h
  induction h with
  | dlam ht => cases e; exact ⟨_, ht, .refl _⟩
  | conv _ c _ ih _ =>
    obtain ⟨_, ht, r⟩ := ih e
    exact ⟨_, ht, r.trans c⟩
  | _ => cases e

private theorem restore (wf : WellFormed Γ) (old : HasType Γ t a)
    (new : HasType Γ u b) (eq : Conv b a) : HasType Γ u a := by
  obtain ⟨_, ha⟩ := old.valid wf
  exact new.conv eq ha

/-- Subject reduction, including reductions in annotations and families.
    The result keeps the original type even when an index changes. -/
theorem HasType.preserve (h : HasType Γ t a) (wf : WellFormed Γ) (p : Par t u) :
    HasType Γ u a := by
  induction h generalizing u with
  | var h => cases p; exact .var h
  | univ => cases p; exact .univ _
  | pi ha _ ia ib =>
    cases p with
    | pi pa pb =>
      exact .pi (ia wf pa) ((ib (.cons wf ha) pb).changeDomain ha pa.steps.conv)
  | sigma ha _ ia ib =>
    cases p with
    | sigma pa pb =>
      exact .sigma (ia wf pa) ((ib (.cons wf ha) pb).changeDomain ha pa.steps.conv)
  | lam ha ht ia it =>
    cases p with
    | lam pa pt =>
      have body := (it (.cons wf ha) pt).changeDomain ha pa.steps.conv
      exact restore wf (.lam ha ht) (.lam (ia wf pa) body) (.pi pa.steps.conv.symm (.refl _))
  | app hf hx ifn ix =>
    cases p with
    | app pf px =>
      exact restore wf (.app hf hx) (.app (ifn wf pf) (ix wf px))
        ((Conv.refl _).inst px.steps.conv.symm)
    | beta pb px =>
      obtain ⟨_, _, ha, body, eq⟩ := (ifn wf (.lam (.refl _) pb)).lam_inv
      obtain ⟨dom, cod⟩ := eq.pi_inv
      have arg := (ix wf px).conv dom.symm ha
      exact restore wf (.app hf hx) (body.inst arg) (cod.inst px.steps.conv.symm)
  | pair hx hb hy ix ib iy =>
    cases p with
    | pair px py pb =>
      obtain ⟨_, ha⟩ := hx.valid wf
      have first := ix wf px
      have family := ib (.cons wf ha) pb
      have second := (iy wf py).conv (pb.steps.conv.inst px.steps.conv) (family.inst first)
      exact restore wf (.pair hx hb hy) (.pair first family second)
        (.sigma (.refl _) pb.steps.conv.symm)
  | fst hp ip =>
    cases p with
    | fst pp => exact .fst (ip wf pp)
    | first px =>
      obtain ⟨_, first, _, eq⟩ := (ip wf (.pair px (.refl _) (.refl _))).pair_inv
      exact restore wf (.fst hp) first eq.sigma_inv.1
  | snd hp ip =>
    cases p with
    | snd pp =>
      have eq := (Par.fst pp).steps.conv.symm
      exact restore wf (.snd hp) (.snd (ip wf pp)) ((Conv.refl _).inst eq)
    | second py =>
      obtain ⟨_, _, second, eq⟩ := (ip wf (.pair (.refl _) py (.refl _))).pair_inv
      exact restore wf (.snd hp) second
        (eq.sigma_inv.2.inst (Par.first (.refl _)).steps.conv.symm)
  | line _ ia =>
    cases p with
    | line pa => exact .line (ia (wf.dsub Dim.shift) pa)
  | dlam _ it =>
    cases p with
    | dlam pt => exact .dlam (it (wf.dsub Dim.shift) pt)
  | dapp hp ip =>
    cases p with
    | dapp pp => exact .dapp (ip wf pp)
    | dbeta pb =>
      obtain ⟨_, body, eq⟩ := (ip wf (.dlam pb)).dlam_inv
      exact restore wf (.dapp hp) (body.dinst _) (eq.line_inv.dinst _)
  | conv _ c hb it _ => exact .conv (it wf p) c hb

theorem HasType.preserveSteps (h : HasType Γ t a) (wf : WellFormed Γ) (p : Steps t u) :
    HasType Γ u a := by
  induction p with
  | refl => exact h
  | step q _ ih => exact ih (h.preserve wf q)

/-- Reducing an inferred type is safe because that type itself has a type. -/
theorem HasType.reduceType (h : HasType Γ t a) (wf : WellFormed Γ) (p : Steps a b) :
    HasType Γ t b := by
  obtain ⟨_, ha⟩ := h.valid wf
  exact h.conv p.conv (ha.preserveSteps wf p)

end Jihoo
