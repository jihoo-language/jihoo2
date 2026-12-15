import Kernel.Compute

/-! A finite pass over a term. Rebuild eliminations after substitution
    so that a freshly exposed function, pair or line can reduce immediately. -/
namespace Jihoo.Tm

-- Force an argument at its first occurrence and share that result.
-- An unused variable never demands its argument.
private def delayed (σ : Nat → Tm) (x : Thunk Tm) : Nat → Tm
  | 0 => x.get
  | i + 1 => σ i

@[inline] private def applyWith (put : (Nat → Tm) → Tm → Tm) (f : Tm) (x : Thunk Tm) : Tm :=
  match f with
  | .lam _ b => put (delayed var x) b
  | _ => .app f x.get

private def first (t : Tm) : Tm := match t with
  | .pair x _ _ => x
  | _ => .fst t

private def second (t : Tm) : Tm := match t with
  | .pair _ y _ => y
  | _ => .snd t

private def atDim (t : Tm) (r : Dim) : Tm := match t with
  | .dlam b => b.dinst r
  | _ => .dapp t r

def contract (put : (Nat → Tm) → Tm → Tm) (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .univ l => .univ l
  | .pi a b => .pi (a.contract put σ) (b.contract put (up σ))
  | .lam a t => .lam (a.contract put σ) (t.contract put (up σ))
  | .app (.lam _ b) x =>
    -- Merge the two substitutions for a normal body. If it contains
    -- redexes, contract them first so they get the full outer pass.
    let arg : Thunk Tm := ⟨fun _ => x.contract put σ⟩
    if b.normal then put (delayed σ arg) b
    else put (delayed var arg) (b.contract put (up σ))
  | .app f x => applyWith put (f.contract put σ) ⟨fun _ => x.contract put σ⟩
  | .sigma a b => .sigma (a.contract put σ) (b.contract put (up σ))
  | .pair x y b => .pair (x.contract put σ) (y.contract put σ) (b.contract put (up σ))
  | .fst (.pair x _ _) => x.contract put σ
  | .snd (.pair _ y _) => y.contract put σ
  | .fst p => first (p.contract put σ)
  | .snd p => second (p.contract put σ)
  | .line a => .line (a.contract put (dwk ∘ σ))
  | .dlam t => .dlam (t.contract put (dwk ∘ σ))
  | .dapp p r => atDim (p.contract put σ) r

variable {put : (Nat → Tm) → Tm → Tm}

-- Extensional equations for the shortcuts on a visible redex.
theorem contract_fst (t : Tm) (σ : Nat → Tm) :
    (.fst t : Tm).contract put σ = first (t.contract put σ) := by cases t <;> rfl

theorem contract_snd (t : Tm) (σ : Nat → Tm) :
    (.snd t : Tm).contract put σ = second (t.contract put σ) := by cases t <;> rfl

private theorem apply_steps (h : ∀ b τ, Steps (b.subst τ) (put τ b)) (f : Tm) (x : Thunk Tm) :
    Steps (.app f x.get) (applyWith put f x) := by
  cases f <;> try exact .refl _
  have e : delayed var x = single x.get := by funext k; cases k <;> rfl
  rw [applyWith, e]
  exact (Par.beta (.refl _) (.refl _)).steps.trans (h _ _)

private theorem direct_steps (h : ∀ b τ, Steps (b.subst τ) (put τ b))
    (σ : Nat → Tm) (a b : Tm) (x : Thunk Tm) :
    Steps (.app (.lam a (b.subst (up σ))) x.get) (put (delayed σ x) b) := by
  apply (Par.beta (.refl _) (.refl _)).steps.trans
  have e : subst (single x.get) ∘ up σ = delayed σ x := by
    funext k
    cases k with
    | zero => rfl
    | succ i => exact inst_wk (σ i) _
  rw [inst, subst_subst, e]
  exact h _ _

theorem contract_steps (h : ∀ b τ, Steps (b.subst τ) (put τ b)) (σ : Nat → Tm) (t : Tm) :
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
    rw [subst]
    apply ((ix σ).map (.app _ ·) fun p => .app (.refl _) p).trans
    have indirect := ((i σ).map (.app · (x.contract put σ)) fun p => .app p (.refl _)).trans
      (apply_steps h _ ⟨fun _ => x.contract put σ⟩)
    cases f <;> try exact indirect
    rw [contract]
    split
    · exact direct_steps h σ _ _ ⟨fun _ => x.contract put σ⟩
    · exact indirect
  | fst t ih =>
    apply ((ih σ).map Tm.fst Par.fst).trans
    rw [contract_fst]
    cases t.contract put σ <;> try exact .refl _
    exact (Par.first (.refl _)).steps
  | snd t ih =>
    apply ((ih σ).map Tm.snd Par.snd).trans
    rw [contract_snd]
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
    with ordinary substitution as its innermost operation. -/
def fuse (t : Tm) : Tm := t.contract (contract subst) var

theorem fuse_steps (t : Tm) : Steps t t.fuse := by
  have h (b : Tm) (σ : Nat → Tm) : Steps (b.subst σ) (b.contract subst σ) :=
    contract_steps (fun _ _ => .refl _) _ _
  simpa only [subst_var, fuse] using contract_steps h var t

end Jihoo.Tm
