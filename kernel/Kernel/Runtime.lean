import Kernel.Erasure

/-! The evaluator below runs on erased programs. The embedding into the
    source calculus occurs only in proofs of correctness and termination. -/
namespace Jihoo.Run

def rename (ρ : Nat → Nat) : Run → Run
  | .var i => .var (ρ i)
  | .unit => .unit
  | .lam t => .lam (rename (Tm.lift ρ) t)
  | .app f x => .app (rename ρ f) (rename ρ x)
  | .pair x y => .pair (rename ρ x) (rename ρ y)
  | .fst p => .fst (rename ρ p)
  | .snd p => .snd (rename ρ p)

private def up (σ : Nat → Run) : Nat → Run
  | 0 => .var 0
  | i+1 => (σ i).rename Nat.succ

def subst (σ : Nat → Run) : Run → Run
  | .var i => σ i
  | .unit => .unit
  | .lam t => .lam (subst (up σ) t)
  | .app f x => .app (subst σ f) (subst σ x)
  | .pair x y => .pair (subst σ x) (subst σ y)
  | .fst p => .fst (subst σ p)
  | .snd p => .snd (subst σ p)

private def single (x : Run) : Nat → Run
  | 0 => x
  | i+1 => .var i

def dev : Run → Run
  | .var i => .var i
  | .unit => .unit
  | .lam t => .lam t.dev
  | .app (.lam b) x => b.dev.subst (single x.dev)
  | .app f x => .app f.dev x.dev
  | .pair x y => .pair x.dev y.dev
  | .fst (.pair x _) => x.dev
  | .snd (.pair _ y) => y.dev
  | .fst p => .fst p.dev
  | .snd p => .snd p.dev

def normal : Run → Bool
  | .var _ | .unit => true
  | .lam t => t.normal
  | .app (.lam _) _ | .fst (.pair ..) | .snd (.pair ..) => false
  | .app f x | .pair f x => f.normal && x.normal
  | .fst p | .snd p => p.normal

variable (r : Run)

theorem embed_rename (ρ : Nat → Nat) : (r.rename ρ).embed = r.embed.rename ρ := by
  induction r generalizing ρ <;> simp [rename, embed, Tm.rename, *]

theorem embed_subst (σ : Nat → Run) :
    (r.subst σ).embed = r.embed.subst (embed ∘ σ) := by
  have h (s : Nat → Run) : embed ∘ up s = Tm.up (embed ∘ s) := by
    funext i; cases i <;> simp [up, Tm.up, Tm.wk, embed, embed_rename]
  induction r generalizing σ <;> simp [subst, embed, Tm.subst, *]

theorem embed_dev : r.dev.embed = r.embed.dev := by
  have e (x : Run) : embed ∘ single x = Tm.single x.embed := by
    funext i; cases i <;> rfl
  induction r with
  | app f x ih ix =>
    cases f <;> simp [dev, embed, Tm.dev, embed_subst, Tm.inst, e, ix] at ih ⊢ <;> simp_all
  | fst p ih | snd p ih =>
    cases p <;> simp [dev, embed, Tm.dev] at ih ⊢ <;> simp_all
  | _ => simp [dev, embed, Tm.dev, *]

private def contract (put : Run → Run → Run) (σ : Nat → Run) : Run → Run
  | .var i => σ i
  | .unit => .unit
  | .lam t => .lam (contract put (up σ) t)
  | .app f x =>
    match contract put σ f with
    | .lam b => put b (contract put σ x)
    | g => .app g (contract put σ x)
  | .pair x y => .pair (contract put σ x) (contract put σ y)
  | .fst p => match contract put σ p with
    | .pair x _ => x
    | t => .fst t
  | .snd p => match contract put σ p with
    | .pair _ y => y
    | t => .snd t

private theorem embed_contract {op : Run → Run → Run} {put : Tm → Tm → Tm}
    (h : ∀ b x, (op b x).embed = put b.embed x.embed) (σ : Nat → Run) :
    (r.contract op σ).embed = r.embed.contract put (embed ∘ σ) := by
  have e (s : Nat → Run) : embed ∘ up s = Tm.up (embed ∘ s) := by
    funext i; cases i <;> simp [up, Tm.up, Tm.wk, embed, embed_rename]
  induction r generalizing σ with
  | app f x i j =>
    rw [embed, Tm.contract, ← i σ, ← j σ, contract]
    cases f.contract op σ <;> first | rfl | exact h _ _
  | fst p i | snd p i =>
    rw [embed, Tm.contract, ← i σ, contract]
    cases p.contract op σ <;> rfl
  | _ => simp [embed, Tm.contract, contract, *] <;> rfl

private def inst (b x : Run) := b.subst (single x)

def fuse (r : Run) := r.contract (fun b x => b.contract inst (single x)) var

theorem embed_fuse : r.fuse.embed = r.embed.fuse := by
  have e (x : Run) : embed ∘ single x = Tm.single x.embed := by
    funext i; cases i <;> rfl
  have beta (b x : Run) : (b.inst x).embed = b.embed.inst x.embed := by
    rw [inst, embed_subst, e, Tm.inst]
  have step (b x : Run) :
      (b.contract inst (single x)).embed = b.embed.contract Tm.inst (Tm.single x.embed) := by
    rw [embed_contract _ beta, e]
  exact embed_contract r step var

theorem embed_normal : r.embed.normal = r.normal := by
  induction r with
  | app f x ih ix =>
    cases f <;> simp [normal, embed, Tm.normal, Tm.head, ix] at ih ⊢ <;> simp_all <;> rfl
  | fst p ih | snd p ih =>
    cases p <;> simp [normal, embed, Tm.normal, Tm.head] at ih ⊢ <;> simp_all <;> rfl
  | _ => simp [normal, embed, Tm.normal, *]

def Produces (r v : Run) := Steps r.embed v.embed ∧ v.normal

theorem Produces.unique {r u v : Run} (a : r.Produces u) (b : r.Produces v) : u = v :=
  embed_inj ((a.1.confluent b.1).normal (by rw [embed_normal]; exact a.2)
    (by rw [embed_normal]; exact b.2))

private local instance : WellFoundedRelation { r : Run // Normalizes r.embed } where
  rel := InvImage Tm.Develops (fun v => v.val.embed)
  wf := ⟨fun v => InvImage.accessible _ v.property.terminates⟩

private def finish (r : Run) (hn : Normalizes r.embed) : { v // r.Produces v } :=
  if h : r.normal then ⟨r, .refl _, h⟩
  else
    have step : Par r.embed r.dev.embed := by rw [embed_dev]; exact (Par.refl _).triangle
    let v := finish r.dev (hn.conv step.steps.conv)
    ⟨v.val, .step step v.property.1, v.property.2⟩
termination_by (⟨r, hn⟩ : { a : Run // Normalizes a.embed })
decreasing_by exact ⟨by rw [embed_normal]; exact h, embed_dev _⟩

def eval (r : Run) (hn : Normalizes r.embed) : { v // r.Produces v } :=
  if done : r.normal then ⟨r, .refl _, done⟩
  else
    have p : Steps r.embed r.fuse.embed := by rw [embed_fuse]; exact Tm.fuse_steps _
    let v := finish r.fuse (hn.conv p.conv)
    ⟨v.val, p.trans v.property.1, v.property.2⟩

end Jihoo.Run
