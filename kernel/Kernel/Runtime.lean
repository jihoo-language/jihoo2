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

theorem embed_normal : r.embed.normal = r.normal := by
  induction r with
  | app f x ih ix =>
    cases f <;> simp [normal, embed, Tm.normal, Tm.head, ix] at ih ⊢ <;> simp_all <;> rfl
  | fst p ih | snd p ih =>
    cases p <;> simp [normal, embed, Tm.normal, Tm.head] at ih ⊢ <;> simp_all <;> rfl
  | _ => simp [normal, embed, Tm.normal, *]

private def delayed (σ : Nat → Run) (x : Thunk Run) : Nat → Run
  | 0 => x.get
  | i+1 => σ i

private def contract (put : (Nat → Run) → Run → Run) (σ : Nat → Run) : Run → Run
  | .var i => σ i
  | .unit => .unit
  | .lam t => .lam (contract put (up σ) t)
  | .app (.lam b) x =>
    let arg : Thunk Run := ⟨fun _ => contract put σ x⟩
    if b.normal then put (delayed σ arg) b
    else put (delayed var arg) (contract put (up σ) b)
  | .app f x =>
    match contract put σ f with
    | .lam b => put (delayed var ⟨fun _ => contract put σ x⟩) b
    | g => .app g (contract put σ x)
  | .pair x y => .pair (contract put σ x) (contract put σ y)
  | .fst (.pair x _) => contract put σ x
  | .snd (.pair _ y) => contract put σ y
  | .fst p => match contract put σ p with
    | .pair x _ => x
    | t => .fst t
  | .snd p => match contract put σ p with
    | .pair _ y => y
    | t => .snd t

private theorem contract_fst (op : (Nat → Run) → Run → Run) (σ : Nat → Run) (p : Run) :
    (.fst p : Run).contract op σ = (match p.contract op σ with
      | .pair x _ => x
      | t => .fst t) := by cases p <;> rfl

private theorem contract_snd (op : (Nat → Run) → Run → Run) (σ : Nat → Run) (p : Run) :
    (.snd p : Run).contract op σ = (match p.contract op σ with
      | .pair _ y => y
      | t => .snd t) := by cases p <;> rfl

private theorem embed_contract {op : (Nat → Run) → Run → Run} {put : (Nat → Tm) → Tm → Tm}
    (h : ∀ b τ, (op τ b).embed = put (embed ∘ τ) b.embed) (σ : Nat → Run) :
    (r.contract op σ).embed = r.embed.contract put (embed ∘ σ) := by
  have e (s : Nat → Run) : embed ∘ up s = Tm.up (embed ∘ s) := by
    funext i; cases i <;> simp [up, Tm.up, Tm.wk, embed, embed_rename]
  induction r generalizing σ with
  | app f x i j =>
    cases f
    case lam b =>
      have body := i σ
      simp only [embed, contract, Tm.contract] at body
      rw [embed, embed, Tm.contract, ← j σ, contract]
      simp only [embed_normal]
      split
      · rw [h]
        congr 1
        funext k; cases k <;> rfl
      · rw [h, (Tm.lam.inj body).2]
        congr 1
        funext k; cases k <;> rfl
    all_goals
      rw [embed, embed, Tm.contract, ← j σ, contract] <;> try solve | simp
      simp only [embed] at i
      rw [← i σ]
      generalize contract op σ _ = g
      cases g <;> try rfl
      simp only [h]
      congr 1
      funext k; cases k <;> rfl
  | fst p i | snd p i =>
    first
    | rw [embed, Tm.contract_fst, ← i σ, contract_fst]
    | rw [embed, Tm.contract_snd, ← i σ, contract_snd]
    cases p.contract op σ <;> rfl
  | _ => simp [embed, Tm.contract, contract, *] <;> rfl

def fuse (r : Run) := r.contract (contract subst) var

theorem embed_fuse : r.fuse.embed = r.embed.fuse := by
  have step (b : Run) (σ : Nat → Run) :
      (b.contract subst σ).embed = b.embed.contract Tm.subst (embed ∘ σ) :=
    embed_contract b embed_subst σ
  exact embed_contract r step var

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
