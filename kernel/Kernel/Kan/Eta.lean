import Kernel.Kan.Probe

/-! Eta expansions for arbitrary dependent functions and pairs.
    These are symbolic inputs justified by closed canonical forms.
    Conversion in the core continues to use beta and projections. -/
namespace Jihoo.Kan.Probe
open Tm

variable {a : Code} {A B : Tm}

def sigma (h : a.ty = Tm.sigma A B) : Probe a where
  expand t := pair (fst t) (snd t) B
  typed := by
    intro Γ t ht
    have ha := a.typed.inContext Γ
    rw [h] at ht ha ⊢
    obtain ⟨_,_,_,hb⟩ := ha.sigma_inv
    exact .pair (.fst ht) hb (.snd ht)
  inst t u := by
    have e := a.typed.inst_closed u
    rw [h,Tm.inst,subst] at e
    change pair (fst (t.inst u)) (snd (t.inst u)) (B.subst (up (single u))) = _
    rw [(Tm.sigma.inj e).2]
  covers := by
    rintro t ⟨x,ht,n⟩ e
    have d := a.normal
    rw [h] at d ht
    have shape := Atomic.nil.pair ht n
    cases x <;> cases shape
    obtain ⟨_,_,_,r⟩ := ht.pair_inv
    simp only [normal,Bool.and_eq_true] at d n
    cases r.sigma_inv.2.normal n.2 d.2
    have l := (e.map fst Par.fst).trans (Par.first (.refl _)).steps.conv
    have r := (e.map snd Par.snd).trans (Par.second (.refl _)).steps.conv
    exact (l.map (fun y => pair y _ _) (fun z => .pair z (.refl _) (.refl _))).trans
      (r.map (fun y => pair _ y _) (fun z => .pair (.refl _) z (.refl _)))

private theorem open_wk (t : Tm) : (t.rename (lift Nat.succ)).inst (var 0) = t := by
  have e : single (var 0) ∘ lift Nat.succ = var := by funext i; cases i <;> rfl
  rw [Tm.inst,subst_rename,e,subst_var]

def pi (h : a.ty = Tm.pi A B) : Probe a where
  expand t := lam A (app t.wk (var 0))
  typed := by
    intro Γ t ht
    have ha := a.typed.inContext Γ
    rw [h] at ht ha ⊢
    obtain ⟨_,_,u,_⟩ := ha.pi_inv
    apply HasType.lam u
    have g : HasType (A :: Γ) t.wk (.pi A.wk (B.rename (lift Nat.succ))) := ht.weaken
    have v := g.app (.var .here)
    rwa [open_wk] at v
  inst t u := by
    have ha := a.typed
    rw [h] at ha
    obtain ⟨_,_,x,_⟩ := ha.pi_inv
    change lam (A.inst u) (app (t.wk.subst (up (single u))) (var 0)) = _
    rw [x.inst_closed]
    simp only [wk,Tm.inst,subst_rename,rename_subst]
    rfl
  covers := by
    rintro t ⟨x,ht,n⟩ e
    have d := a.normal
    rw [h] at ht d
    have shape := Atomic.nil.function ht n
    cases x <;> cases shape
    obtain ⟨_,_,_,_,r⟩ := ht.lam_inv
    simp only [normal,Bool.and_eq_true] at d n
    cases r.pi_inv.1.normal n.1 d.1
    have f := (e.map wk (fun z => z.rename _)).map (app · (var 0)) (fun z => .app z (.refl _))
    have step := f.trans (Par.beta (.refl _) (.refl _)).steps.conv
    rw [open_wk] at step
    exact step.map (lam A) fun z => .lam (.refl _) z

def eta (a : Code) : Probe a :=
  match h : a.ty with
  | .sigma _ _ => sigma h
  | .pi _ _ => pi h
  | _ => .input a

end Jihoo.Kan.Probe
