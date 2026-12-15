import Kernel.Interval

/-! Specification of the dependent core. The syntax, binding operations,
    computation and typing judgments here are independent of inference,
    the normalization algorithm and its termination proof. -/
namespace Jihoo

/-- Index zero is the last binder. The family in a pair binds its first
    component, just as the codomain of a dependent sum does. -/
inductive Tm where
  | var (i : Nat)
  | univ (level : Nat)
  | pi (domain codomain : Tm)
  | lam (domain body : Tm)
  | app (fn arg : Tm)
  | sigma (domain family : Tm)
  | pair (first second family : Tm)
  | fst (p : Tm)
  | snd (p : Tm)
  | line (family : Tm)
  | dlam (body : Tm)
  | dapp (p : Tm) (r : Dim)
  deriving DecidableEq, Repr

namespace Tm

def lift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .univ l => .univ l
  | .pi a b => .pi (rename ρ a) (rename (lift ρ) b)
  | .lam a t => .lam (rename ρ a) (rename (lift ρ) t)
  | .app f x => .app (rename ρ f) (rename ρ x)
  | .sigma a b => .sigma (rename ρ a) (rename (lift ρ) b)
  | .pair x y b => .pair (rename ρ x) (rename ρ y) (rename (lift ρ) b)
  | .fst p => .fst (rename ρ p)
  | .snd p => .snd (rename ρ p)
  | .line a => .line (rename ρ a)
  | .dlam t => .dlam (rename ρ t)
  | .dapp p r => .dapp (rename ρ p) r

abbrev wk := rename Nat.succ

/-- Dimension zero is the most recent interval binder. Crossing a
    term binder leaves dimensions alone. -/
def dsub (θ : Nat → Dim) : Tm → Tm
  | .var i => .var i
  | .univ l => .univ l
  | .pi a b => .pi (dsub θ a) (dsub θ b)
  | .lam a t => .lam (dsub θ a) (dsub θ t)
  | .app f x => .app (dsub θ f) (dsub θ x)
  | .sigma a b => .sigma (dsub θ a) (dsub θ b)
  | .pair x y b => .pair (dsub θ x) (dsub θ y) (dsub θ b)
  | .fst p => .fst (dsub θ p)
  | .snd p => .snd (dsub θ p)
  | .line a => .line (dsub (Dim.up θ) a)
  | .dlam t => .dlam (dsub (Dim.up θ) t)
  | .dapp p r => .dapp (dsub θ p) (r.subst θ)

abbrev dwk := dsub Dim.shift
def dinst (t : Tm) (r : Dim) := t.dsub (Dim.single r)

def up (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i + 1 => (σ i).wk

def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .univ l => .univ l
  | .pi a b => .pi (subst σ a) (subst (up σ) b)
  | .lam a t => .lam (subst σ a) (subst (up σ) t)
  | .app f x => .app (subst σ f) (subst σ x)
  | .sigma a b => .sigma (subst σ a) (subst (up σ) b)
  | .pair x y b => .pair (subst σ x) (subst σ y) (subst (up σ) b)
  | .fst p => .fst (subst σ p)
  | .snd p => .snd (subst σ p)
  | .line a => .line (subst (dwk ∘ σ) a)
  | .dlam t => .dlam (subst (dwk ∘ σ) t)
  | .dapp p r => .dapp (subst σ p) r

def single (x : Tm) : Nat → Tm
  | 0 => x
  | i + 1 => .var i

def inst (b x : Tm) := b.subst (single x)

end Tm

/-- Parallel beta and projection reduction. One step can contract any
    collection of redexes already present in the input. -/
inductive Par : Tm → Tm → Prop where
  | var (i) : Par (.var i) (.var i)
  | univ (l) : Par (.univ l) (.univ l)
  | pi {a a' b b'} : Par a a' → Par b b' → Par (.pi a b) (.pi a' b')
  | lam {a a' b b'} : Par a a' → Par b b' → Par (.lam a b) (.lam a' b')
  | app {f f' x x'} : Par f f' → Par x x' → Par (.app f x) (.app f' x')
  | sigma {a a' b b'} : Par a a' → Par b b' → Par (.sigma a b) (.sigma a' b')
  | pair {x x' y y' b b'} :
      Par x x' → Par y y' → Par b b' → Par (.pair x y b) (.pair x' y' b')
  | fst {p p'} : Par p p' → Par (.fst p) (.fst p')
  | snd {p p'} : Par p p' → Par (.snd p) (.snd p')
  | line {a a'} : Par a a' → Par (.line a) (.line a')
  | dlam {t t'} : Par t t' → Par (.dlam t) (.dlam t')
  | dapp {p p' r} : Par p p' → Par (.dapp p r) (.dapp p' r)
  | dbeta {t t' r} : Par t t' → Par (.dapp (.dlam t) r) (t'.dinst r)
  | beta {a b b' x x'} : Par b b' → Par x x' → Par (.app (.lam a b) x) (b'.inst x')
  | first {x x' y b} : Par x x' → Par (.fst (.pair x y b)) x'
  | second {x y y' b} : Par y y' → Par (.snd (.pair x y b)) y'

inductive Steps : Tm → Tm → Prop where
  | refl (t : Tm) : Steps t t
  | step {t u v : Tm} : Par t u → Steps u v → Steps t v

/-- Conversion means having a common reduct. -/
def Conv (t u : Tm) := ∃ w, Steps t w ∧ Steps u w

abbrev Ctx := List Tm

/-- Each declaration is relative to the older entries in the context. -/
inductive Lookup : Ctx → Nat → Tm → Prop where
  | here {Γ a} : Lookup (a :: Γ) 0 a.wk
  | there {Γ i a b} : Lookup Γ i a → Lookup (b :: Γ) (i+1) a.wk

/-- Declarative typing. Conversion may only change the type to another
    well-formed type. Universe levels are exact, with no cumulativity. -/
inductive HasType : Ctx → Tm → Tm → Prop where
  | var {Γ i a} : Lookup Γ i a → HasType Γ (.var i) a
  | univ {Γ} (l) : HasType Γ (.univ l) (.univ (l+1))
  | pi {Γ a b i j} : HasType Γ a (.univ i) → HasType (a :: Γ) b (.univ j) →
      HasType Γ (.pi a b) (.univ (max i j))
  | lam {Γ a b t i} : HasType Γ a (.univ i) → HasType (a :: Γ) t b →
      HasType Γ (.lam a t) (.pi a b)
  | app {Γ f x a b} : HasType Γ f (.pi a b) → HasType Γ x a →
      HasType Γ (.app f x) (b.inst x)
  | sigma {Γ a b i j} : HasType Γ a (.univ i) → HasType (a :: Γ) b (.univ j) →
      HasType Γ (.sigma a b) (.univ (max i j))
  | pair {Γ x y a b i} : HasType Γ x a → HasType (a :: Γ) b (.univ i) →
      HasType Γ y (b.inst x) → HasType Γ (.pair x y b) (.sigma a b)
  | fst {Γ p a b} : HasType Γ p (.sigma a b) → HasType Γ (.fst p) a
  | snd {Γ p a b} : HasType Γ p (.sigma a b) → HasType Γ (.snd p) (b.inst (.fst p))
  | line {Γ a i} : HasType (Γ.map Tm.dwk) a (.univ i) → HasType Γ (.line a) (.univ i)
  | dlam {Γ t a} : HasType (Γ.map Tm.dwk) t a → HasType Γ (.dlam t) (.line a)
  | dapp {Γ p a r} : HasType Γ p (.line a) → HasType Γ (.dapp p r) (a.dinst r)
  | conv {Γ t a b i} : HasType Γ t a → Conv a b → HasType Γ b (.univ i) → HasType Γ t b

inductive WellFormed : Ctx → Prop where
  | nil : WellFormed []
  | cons {Γ a i} : WellFormed Γ → HasType Γ a (.univ i) → WellFormed (a :: Γ)

end Jihoo
