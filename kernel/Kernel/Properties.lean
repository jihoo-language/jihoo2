import Kernel.Model

namespace Jihoo
open Tm

variable {Γ : Ctx} {a b t : Tm} {i j : Nat}

theorem Lookup.unique (h : Lookup Γ i a) (k : Lookup Γ i b) : a = b := by
  induction h generalizing b with
  | here => cases k; rfl
  | there _ ih => cases k with | there l => rw [ih l]

/-- Remove a final chain of conversions before comparing two derivations. -/
def Premises (Γ : Ctx) (t u : Tm) : Prop :=
  match t with
  | .var k => Lookup Γ k u
  | .univ l => u = .univ (l+1)
  | .pi a b | .sigma a b =>
    ∃ i j, HasType Γ a (.univ i) ∧ HasType (a :: Γ) b (.univ j) ∧ u = .univ (max i j)
  | .lam a body => ∃ i b, HasType Γ a (.univ i) ∧ HasType (a :: Γ) body b ∧ u = .pi a b
  | .app f x => ∃ a b, HasType Γ f (.pi a b) ∧ HasType Γ x a ∧ u = b.inst x
  | .pair x y b =>
    ∃ i a, HasType Γ x a ∧ HasType (a :: Γ) b (.univ i) ∧ HasType Γ y (b.inst x) ∧ u = .sigma a b
  | .fst p => ∃ a b, HasType Γ p (.sigma a b) ∧ u = a
  | .snd p => ∃ a b, HasType Γ p (.sigma a b) ∧ u = b.inst (.fst p)
  | .line b => ∃ i, HasType (Γ.map dwk) b (.univ i) ∧ u = .univ i
  | .dlam body => ∃ b, HasType (Γ.map dwk) body b ∧ u = .line b
  | .dapp p r => ∃ b, HasType Γ p (.line b) ∧ u = b.dinst r

theorem premises (h : HasType Γ t a) : ∃ u, Premises Γ t u ∧ Conv u a := by
  induction h with
  | conv _ c _ ih _ =>
    obtain ⟨_, v, r⟩ := ih
    exact ⟨_, v, r.trans c⟩
  | var l => exact ⟨_, l, .refl _⟩
  | univ => exact ⟨_, rfl, .refl _⟩
  | pi ha hb | sigma ha hb => exact ⟨_, ⟨_, _, ha, hb, rfl⟩, .refl _⟩
  | lam ha ht | app ha ht => exact ⟨_, ⟨_, _, ha, ht, rfl⟩, .refl _⟩
  | pair hx hb hy => exact ⟨_, ⟨_, _, hx, hb, hy, rfl⟩, .refl _⟩
  | fst hf | snd hf => exact ⟨_, ⟨_, _, hf, rfl⟩, .refl _⟩
  | line h | dlam h | dapp h => exact ⟨_, ⟨_, h, rfl⟩, .refl _⟩

/-- Any two types of the same explicit term agree up to conversion. -/
theorem HasType.unique (h : HasType Γ t a) (k : HasType Γ t b) : Conv a b := by
  induction h generalizing b with
  | conv _ c _ ih _ => exact c.symm.trans (ih k)
  | var l =>
    obtain ⟨_, l', eq⟩ := premises k
    rw [l.unique l']
    exact eq
  | univ =>
    obtain ⟨_, rfl, eq⟩ := premises k
    exact eq
  | pi _ _ ia ib | sigma _ _ ia ib =>
    obtain ⟨_, ⟨_, _, ha, hb, rfl⟩, eq⟩ := premises k
    rw [(ia ha).univ_inv, (ib hb).univ_inv]
    exact eq
  | lam _ _ _ it =>
    obtain ⟨_, ⟨_, _, _, ht, rfl⟩, eq⟩ := premises k
    exact (Conv.pi (.refl _) (it ht)).trans eq
  | app _ _ ifn _ =>
    obtain ⟨_, ⟨_, _, hf, _, rfl⟩, eq⟩ := premises k
    exact ((ifn hf).pi_inv.2.inst (.refl _)).trans eq
  | pair _ _ _ ix _ _ =>
    obtain ⟨_, ⟨_, _, hx, _, _, rfl⟩, eq⟩ := premises k
    exact (Conv.sigma (ix hx) (.refl _)).trans eq
  | fst _ ip =>
    obtain ⟨_, ⟨_, _, hp, rfl⟩, eq⟩ := premises k
    exact (ip hp).sigma_inv.1.trans eq
  | snd _ ip =>
    obtain ⟨_, ⟨_, _, hp, rfl⟩, eq⟩ := premises k
    exact ((ip hp).sigma_inv.2.inst (.refl _)).trans eq
  | line _ ia =>
    obtain ⟨_, ⟨_, ha, rfl⟩, eq⟩ := premises k
    exact (ia ha).trans eq
  | dlam _ it =>
    obtain ⟨_, ⟨_, ht, rfl⟩, eq⟩ := premises k
    exact (it ht).line.trans eq
  | dapp _ ip =>
    obtain ⟨_, ⟨_, hp, rfl⟩, eq⟩ := premises k
    exact ((ip hp).line_inv.dinst _).trans eq

theorem no_self_universe (Γ : Ctx) (i : Nat) : ¬ HasType Γ (.univ i) (.univ i) := by
  intro h
  exact Nat.succ_ne_self i ((HasType.univ i).unique h).univ_inv

/-- Weak-head values. Closures and pair components may contain redexes. -/
inductive Value : Tm → Prop where
  | univ (l : Nat) : Value (.univ l)
  | pi (a b : Tm) : Value (.pi a b)
  | sigma (a b : Tm) : Value (.sigma a b)
  | lam (a t : Tm) : Value (.lam a t)
  | pair (x y b : Tm) : Value (.pair x y b)
  | line (a : Tm) : Value (.line a)
  | dlam (t : Tm) : Value (.dlam t)

/-- In a context of types and elements of those types there is no
    variable to head a stuck application or projection. -/
def Atomic (Γ : Ctx) :=
  ∀ {i b}, Lookup Γ i b → headStep b = none ∧ (b.head = .sort ∨ b.head = .index)

private def Canonical (t a : Tm) : Prop :=
  match t with
  | .var _ => headStep a = none → a.head = .sort ∨ a.head = .index
  | .lam .. => headStep a = none → a.head = .pi
  | .pair .. => headStep a = none → a.head = .sigma
  | .dlam .. => headStep a = none → a.head = .line
  | .app .. | .fst .. | .snd .. | .dapp .. => False
  | _ => headStep a = none → a.head = .sort

private theorem functionValue (h : Canonical t (.pi a b)) : t.head = .lam := by
  cases t <;> simp [Canonical, headStep, head] at h ⊢

private theorem pairValue (h : Canonical t (.sigma a b)) : t.head = .pair := by
  cases t <;> simp [Canonical, headStep, head] at h ⊢

private theorem lineValue (h : Canonical t (.line a)) : t.head = .dlam := by
  cases t <;> simp [Canonical, headStep, head] at h ⊢

private theorem canonical (types : Atomic Γ)
    (typed : HasType Γ t a) (halt : headStep t = none) : Canonical t a := by
  induction t generalizing a with
  | var =>
    obtain ⟨_, p, e⟩ := premises typed
    obtain ⟨done, tag⟩ := types p
    intro ha
    rwa [← e.head done ha]
  | univ =>
    obtain ⟨_, rfl, e⟩ := premises typed
    exact fun ha => (e.head rfl ha).symm
  | pi | sigma | lam =>
    obtain ⟨_, ⟨_, _, _, _, rfl⟩, e⟩ := premises typed
    exact fun ha => (e.head rfl ha).symm
  | pair =>
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, e⟩ := premises typed
    exact fun ha => (e.head rfl ha).symm
  | app f x ih _ =>
    obtain ⟨_, ⟨_, _, hf, _, _⟩, _⟩ := premises typed
    obtain ⟨done, no⟩ := app_halt.mp halt
    exact (no (functionValue (ih hf done))).elim
  | fst p ih =>
    obtain ⟨_, ⟨_, _, hp, _⟩, _⟩ := premises typed
    obtain ⟨done, no⟩ := fst_halt.mp halt
    exact (no (pairValue (ih hp done))).elim
  | snd p ih =>
    obtain ⟨_, ⟨_, _, hp, _⟩, _⟩ := premises typed
    obtain ⟨done, no⟩ := snd_halt.mp halt
    exact (no (pairValue (ih hp done))).elim
  | line | dlam =>
    obtain ⟨_, ⟨_, _, rfl⟩, e⟩ := premises typed
    exact fun ha => (e.head rfl ha).symm
  | dapp p _ ih =>
    obtain ⟨_, ⟨_, hp, _⟩, _⟩ := premises typed
    obtain ⟨done, no⟩ := dapp_halt.mp halt
    exact (no (lineValue (ih hp done))).elim

theorem Atomic.nil : Atomic [] := by intro i b l; cases l

theorem Atomic.pair {b : Tm} (ctx : Atomic Γ) (h : HasType Γ t (.sigma a b))
    (d : t.normal) : t.head = .pair :=
  pairValue (canonical ctx h (normal_halt d))

theorem Atomic.line (ctx : Atomic Γ) (h : HasType Γ t (.line a))
    (d : t.normal) : t.head = .dlam :=
  lineValue (canonical ctx h (normal_halt d))

theorem Atomic.function {b : Tm} (ctx : Atomic Γ) (h : HasType Γ t (.pi a b))
    (d : t.normal) : t.head = .lam :=
  functionValue (canonical ctx h (normal_halt d))

theorem Atomic.element (ctx : Atomic Γ) (h : HasType Γ t (.var i)) (d : t.normal) :
    t.head = .index := by
  have shape := canonical ctx h (normal_halt d)
  cases t <;> simp [Canonical, headStep, head] at shape ⊢

theorem progress (typed : HasType [] t a) (halt : headStep t = none) : Value t := by
  have h := canonical Atomic.nil typed halt
  cases t <;> try constructor
  case var =>
    obtain ⟨_, p, _⟩ := premises typed
    simp only [Premises] at p
    cases p
  all_goals exact h.elim

/-- A hypothetical inhabitant applied to the only variable A : Uᵢ
    would yield a normal form of type A in this one-entry context.
    Each possible head has a different type. -/
theorem consistency (i : Nat) (t : Tm) : ¬ HasType [] t (.pi (.univ i) (.var 0)) := by
  intro h
  have term : HasType [.univ i] (.app t.wk (.var 0)) (.var 0) :=
    .app (a := .univ i) (b := .var 0) h.weaken (.var .here)
  have wf : WellFormed [.univ i] := .cons .nil (.univ i)
  obtain ⟨u, p, done⟩ := term.normalizes wf
  have types : Atomic [.univ i] := by
    intro k b l
    cases l with
    | here => exact ⟨rfl, .inl rfl⟩
    | there v => cases v
  have hu := term.preserveSteps wf p
  have e := types.element hu done
  cases u <;> cases e
  obtain ⟨_, l, c⟩ := premises hu
  simp only [Premises] at l
  cases l with
  | here => cases c.head rfl rfl
  | there l => cases l

end Jihoo
