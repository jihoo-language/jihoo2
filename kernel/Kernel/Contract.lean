import Kernel.Reduction

/-! A finite pass over a term. Rebuild eliminations after substitution
    so that a freshly exposed function, pair or line can reduce immediately. -/
namespace Jihoo.Tm

private def applyWith (put : Tm → Tm → Tm) (f x : Tm) : Tm :=
  match f with
  | .lam _ b => put b x
  | _ => .app f x

private def first (t : Tm) : Tm := match t with
  | .pair x _ _ => x
  | _ => .fst t

private def second (t : Tm) : Tm := match t with
  | .pair _ y _ => y
  | _ => .snd t

private def atDim (t : Tm) (r : Dim) : Tm := match t with
  | .dlam b => b.dinst r
  | _ => .dapp t r

def contract (put : Tm → Tm → Tm) (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .univ l => .univ l
  | .pi a b => .pi (a.contract put σ) (b.contract put (up σ))
  | .lam a t => .lam (a.contract put σ) (t.contract put (up σ))
  | .app f x => applyWith put (f.contract put σ) (x.contract put σ)
  | .sigma a b => .sigma (a.contract put σ) (b.contract put (up σ))
  | .pair x y b => .pair (x.contract put σ) (y.contract put σ) (b.contract put (up σ))
  | .fst p => first (p.contract put σ)
  | .snd p => second (p.contract put σ)
  | .line a => .line (a.contract put (dwk ∘ σ))
  | .dlam t => .dlam (t.contract put (dwk ∘ σ))
  | .dapp p r => atDim (p.contract put σ) r

variable {put : Tm → Tm → Tm}

private theorem apply_steps (h : ∀ b x, Steps (b.inst x) (put b x)) (f x : Tm) :
    Steps (.app f x) (applyWith put f x) := by
  cases f <;> try exact .refl _
  exact (Par.beta (.refl _) (.refl _)).steps.trans (h _ _)

theorem contract_steps (h : ∀ b x, Steps (b.inst x) (put b x)) (σ : Nat → Tm) (t : Tm) :
    Steps (t.subst σ) (t.contract put σ) := by
  induction t generalizing σ with
  | var | univ => exact .refl _
  | pi a b ia ib =>
    exact ((ia σ).map (.pi · _) fun p => .pi p (.refl _)).trans
      ((ib (up σ)).map (.pi _ ·) fun p => .pi (.refl _) p)
  | lam a b ia ib =>
    exact ((ia σ).map (.lam · _) fun p => .lam p (.refl _)).trans
      ((ib (up σ)).map (.lam _ ·) fun p => .lam (.refl _) p)
  | sigma a b ia ib =>
    exact ((ia σ).map (.sigma · _) fun p => .sigma p (.refl _)).trans
      ((ib (up σ)).map (.sigma _ ·) fun p => .sigma (.refl _) p)
  | pair x y b ix iy ib =>
    exact ((ix σ).map (.pair · _ _) fun p => .pair p (.refl _) (.refl _)).trans
      (((iy σ).map (.pair _ · _) fun p => .pair (.refl _) p (.refl _)).trans
        ((ib (up σ)).map (.pair _ _ ·) fun p => .pair (.refl _) (.refl _) p))
  | app f x i ix =>
    exact ((i σ).map (.app · _) fun p => .app p (.refl _)).trans
      (((ix σ).map (.app _ ·) fun p => .app (.refl _) p).trans (apply_steps h _ _))
  | fst t ih =>
    apply ((ih σ).map Tm.fst Par.fst).trans
    rw [contract]
    cases t.contract put σ <;> try exact .refl _
    exact (Par.first (.refl _)).steps
  | snd t ih =>
    apply ((ih σ).map Tm.snd Par.snd).trans
    rw [contract]
    cases t.contract put σ <;> try exact .refl _
    exact (Par.second (.refl _)).steps
  | line t ih => exact (ih _).map Tm.line Par.line
  | dlam t ih => exact (ih _).map Tm.dlam Par.dlam
  | dapp t r ih =>
    apply ((ih σ).map (.dapp · r) Par.dapp).trans
    rw [contract]
    cases t.contract put σ <;> try exact .refl _
    exact (Par.dbeta (.refl _)).steps

/-- A single outer pass. Inside a beta step, run the same traversal
    with ordinary instantiation as its innermost operation. -/
def fuse (t : Tm) : Tm := t.contract (fun b x => b.contract inst (single x)) var

theorem fuse_steps (t : Tm) : Steps t t.fuse := by
  have h (b x : Tm) : Steps (b.inst x) (b.contract inst (single x)) :=
    contract_steps (fun _ _ => .refl _) _ _
  simpa only [subst_var, fuse] using contract_steps h var t

end Jihoo.Tm
