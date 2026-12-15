import Kernel.Cube

/-! The runtime fragment has no interval indices or type annotations.
    Ordinary arguments are retained. An explicit type passed in a term
    position becomes unit. -/
namespace Jihoo

inductive Run where
  | var (i : Nat)
  | unit
  | lam (body : Run)
  | app (fn arg : Run)
  | pair (x y : Run)
  | fst (p : Run)
  | snd (p : Run)
  deriving Repr, DecidableEq

def Tm.erase : Tm → Run
  | .var i => .var i
  | .univ _ | .pi .. | .sigma .. | .line _ => .unit
  | .lam _ t => .lam t.erase
  | .app f x => .app f.erase x.erase
  | .pair x y _ => .pair x.erase y.erase
  | .fst p => .fst p.erase
  | .snd p => .snd p.erase
  | .dlam t | .dapp t _ => t.erase

/-- Use the raw beta and projection rules as the semantics of the
    fragment. The inert annotation stands for unit and never reduces. -/
def Run.embed : Run → Tm
  | .var i => .var i
  | .unit => .univ 0
  | .lam t => .lam (.univ 0) t.embed
  | .app f x => .app f.embed x.embed
  | .pair x y => .pair x.embed y.embed (.univ 0)
  | .fst p => .fst p.embed
  | .snd p => .snd p.embed

@[simp] theorem Run.erase_embed (r : Run) : r.embed.erase = r := by
  induction r <;> simp [embed, Tm.erase, *]

theorem Run.embed_inj {x y : Run} (h : x.embed = y.embed) : x = y := by
  simpa using congrArg Tm.erase h

namespace Tm

variable (t x : Tm) (ρ : Nat → Nat) (σ : Nat → Tm)

@[simp] theorem erase_dsub (θ : Nat → Dim) : (t.dsub θ).erase = t.erase := by
  induction t generalizing θ <;> simp [dsub, erase, *]

theorem erase_rename : (t.rename ρ).erase.embed = t.erase.embed.rename ρ := by
  induction t generalizing ρ <;> simp [rename, erase, Run.embed, *]

theorem erase_subst :
    (t.subst σ).erase.embed = t.erase.embed.subst (fun i => (σ i).erase.embed) := by
  have lift (s : Nat → Tm) :
      (fun i => (up s i).erase.embed) = up (fun i => (s i).erase.embed) := by
    funext i; cases i <;> simp [up, wk, erase_rename, erase, Run.embed]
  induction t generalizing σ <;> simp [subst, erase, Run.embed, dwk, *]

theorem erase_inst : (t.inst x).erase.embed = t.erase.embed.inst x.erase.embed := by
  unfold inst
  rw [erase_subst]
  congr 1; funext i; cases i <;> rfl

end Tm

open Tm
variable {Γ : Ctx} {a b t u x y : Tm}

/-- Every source reduction is matched by a runtime reduction.
    Dimension beta steps become identity steps. -/
theorem Par.erase (h : Par t u) : Par t.erase.embed u.erase.embed := by
  induction h with
  | beta _ _ ib ix => rw [Tm.erase_inst]; exact .beta ib ix
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | dbeta _ ih => rw [dinst, erase_dsub]; exact ih
  | dlam _ ih | dapp _ ih => exact ih
  | lam _ _ _ it => exact .lam (.refl _) it
  | app _ _ ifn ix => exact .app ifn ix
  | pair _ _ _ ix iy _ => exact .pair ix iy (.refl _)
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | var | univ | pi | sigma | line => exact .refl _

theorem Steps.erase (h : Steps t u) : Steps t.erase.embed u.erase.embed :=
  h.map (fun v => v.erase.embed) Par.erase

theorem Conv.erase (h : Conv t u) : Conv t.erase.embed u.erase.embed :=
  h.map (fun v => v.erase.embed) Par.erase

/-- Even disjoint faces of a single filling must have convertible
    erasures. The two restrictions may fix entirely different coordinates. -/
theorem Fills.erase_agreement {Γ : Ctx} {sides : List Side} {s r : Side} {θ η : Nat → Dim}
    (h : Fills Γ a t sides) (ms : s ∈ sides) (mr : r ∈ sides)
    (hs : s.condition.subst θ = Dim.one) (hr : r.condition.subst η = Dim.one) :
    Conv s.value.erase.embed r.value.erase.embed := by
  have left := (h.2 s ms θ hs).2.erase
  have right := (h.2 r mr η hr).2.erase
  simp only [Tm.erase_dsub] at left right
  exact left.symm.trans right

theorem HasPath.erase (h : HasPath Γ a x y t) : Conv x.erase.embed y.erase.embed :=
  h.left.2.erase.symm.trans h.right.2.erase

private theorem notDimLambda (h : HasType Γ t a) (value : headStep a = none)
    (shape : a.head ≠ .line) : t.head ≠ .dlam := by
  intro eq
  cases t <;> cases eq
  obtain ⟨_, _, c⟩ := h.dlam_inv
  exact shape (c.head rfl value).symm

private theorem notLambda (h : HasType Γ t (.line a)) : t.head ≠ .lam := by
  intro eq
  cases t <;> cases eq
  obtain ⟨_, _, _, _, c⟩ := h.lam_inv
  cases c.head rfl rfl

private theorem notPair (h : HasType Γ t (.line a)) : t.head ≠ .pair := by
  intro eq
  cases t <;> cases eq
  obtain ⟨_, _, _, c⟩ := h.pair_inv
  cases c.head rfl rfl


-- Erasing an interval abstraction can expose a lambda or a pair.
-- The typing of the surrounding elimination rules out a new redex.
private def Reflects (t : Tm) :=
  t.head ≠ .dlam →
    (t.erase.embed.head = .lam → t.head = .lam) ∧
    (t.erase.embed.head = .pair → t.head = .pair)

private theorem erase_normal_aux (h : HasType Γ t a) (done : t.normal) :
    t.erase.embed.normal ∧ Reflects t := by
  induction h with
  | app hf _ ifn ix =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at done
    obtain ⟨df, ref⟩ := ifn done.1.2
    have no := (ref (notDimLambda hf rfl (by simp [head]))).1
    constructor
    · simp only [Tm.erase, Run.embed, normal, Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨fun e => done.1.1 (no e), df⟩, (ix done.2).1⟩
    · simp [Reflects, Tm.erase, Run.embed, head]
  | fst hp ip | snd hp ip =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at done
    obtain ⟨dp, ref⟩ := ip done.2
    have no := (ref (notDimLambda hp rfl (by simp [head]))).2
    constructor
    · simp only [Tm.erase, Run.embed, normal, Bool.and_eq_true, bne_iff_ne]
      exact ⟨fun e => done.1 (no e), dp⟩
    · simp [Reflects, Tm.erase, Run.embed, head]
  | dapp hp ip =>
    simp only [normal, Bool.and_eq_true, bne_iff_ne] at done
    obtain ⟨dp, ref⟩ := ip done.2
    exact ⟨dp, fun _ => ⟨fun e => (notLambda hp ((ref done.1).1 e)).elim,
      fun e => (notPair hp ((ref done.1).2 e)).elim⟩⟩
  | conv _ _ _ it _ => exact it done
  | dlam _ it => exact ⟨(it done).1, fun h => (h rfl).elim⟩
  | lam _ _ _ it =>
    simp only [normal, Bool.and_eq_true] at done
    simp [Reflects, Tm.erase, Run.embed, normal, head, (it done.2).1]
  | pair _ _ _ ix _ iy =>
    simp only [normal, Bool.and_eq_true] at done
    simp [Reflects, Tm.erase, Run.embed, normal, head, (ix done.1.1).1, (iy done.1.2).1]
  | _ => simp [Reflects, Tm.erase, Run.embed, normal, head]

theorem HasType.erase_normal (h : HasType Γ t a) (done : t.normal) : t.erase.embed.normal :=
  (erase_normal_aux h done).1


theorem HasType.erased_normalizes (h : HasType Γ t a) (wf : WellFormed Γ) :
    Normalizes t.erase.embed := by
  obtain ⟨v, p, done⟩ := h.normalizes wf
  exact ⟨_, p.erase, (h.preserveSteps wf p).erase_normal done⟩

/-- Checked normal endpoints compile to literally identical programs. -/
theorem HasPath.same_code (h : HasPath Γ a x y t) (nx : x.normal) (ny : y.normal) :
    x.erase = y.erase :=
  Run.embed_inj (h.erase.normal (h.left.1.erase_normal nx) (h.right.1.erase_normal ny))

end Jihoo
