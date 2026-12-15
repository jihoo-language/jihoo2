import Word.Toggle

/-! Untrusted path expressions contain raw terms and finite type
    descriptions. No field of the syntax requires a typing proof. -/
namespace Jihoo.Proof
open Kan

/-- The finite domains supported by the exhaustive inverse checker. -/
inductive Domain where
  | bit
  | prod (a b : Domain)
  | lines (a : Domain)
  deriving Repr, DecidableEq

def Domain.code : Domain → Code
  | .bit => Word.bitCode
  | .prod a b => a.code.prod b.code
  | .lines a => a.code.lines

def Domain.block (d : Domain) : Nat → Domain
  | 0 => d
  | n+1 =>
    let e := d.block n
    .prod e e

theorem Domain.block_code (d : Domain) (n : Nat) :
    (d.block n).code = d.code.block n := by
  induction n <;> simp [block,code,Code.block, *]

def Domain.enumerate : (d : Domain) → Enumeration d.code
  | .bit => Word.bits
  | .prod a b => a.enumerate.prod b.enumerate
  | .lines a => a.enumerate.lines

private def base (t : Tm) : Option (Σ a, Probe a) := do
  let a ← (Code.ofType t).toOption
  return ⟨a, Probe.eta a⟩

/-- Recurse into both components when the second type is closed.
    With a dependent family, expose the two projections together. -/
private def decompose : Tm → Option (Σ a, Probe a)
  | .sigma x y =>
    (do
      let ⟨a,l⟩ ← decompose x
      let ⟨b,r⟩ ← decompose y
      return ⟨a.prod b,l.prod r⟩) <|> base (.sigma x y)
  | .line t => do
    let ⟨a,s⟩ ← decompose t
    return ⟨a.lines,s.lines⟩
  | t => if t = Word.bit then some ⟨Word.bitCode,Word.bitProbe⟩ else base t

def probe (a : Code) : Probe a :=
  match decompose a.ty with
  | some ⟨b,s⟩ => if h : b = a then h ▸ s else Probe.eta a
  | none => Probe.eta a

inductive Expr where
  | ref (index : Nat)
  | refl (a : Tm)
  | ua (a b : Domain) (forward backward : Tm)
  | iso (a b forward backward : Tm)
  | toggle (a f : Tm)
  | swap (a b : Tm)
  | assoc (a b c : Tm)
  | reverse (p : Expr)
  | trans (p q : Expr)
  | prod (p q : Expr)
  | block (n : Nat) (p : Expr)
  deriving Repr, DecidableEq

/-- An inferred pair of endpoint types with an executable path. -/
structure Checked where
  source : Code
  target : Code
  route : Route source target

namespace Checked

def ofRoute {a b : Code} (p : Route a b) : Checked := ⟨a,b,p⟩

def reverse (p : Checked) := ofRoute p.route.reverse

def prod (p q : Checked) := ofRoute (p.route.prod q.route)

def trans (p q : Checked) (h : p.target = q.source) : Checked :=
  ofRoute (p.route.trans (h.symm ▸ q.route : Route p.target q.target))

def block (n : Nat) (p : Checked) := ofRoute (p.route.block n)

end Checked

abbrev Scope := Array Checked

def Names (t : Tm) (a : Code) := HasType [] t (.univ a.level) ∧ Conv t a.ty

/-- A declarative specification of the permissible derivations.
    In particular the middle types of a composite must coincide after
    normalization. Each finite equivalence must restore all typed terms. -/
def Derives (e : Expr) (r : Checked) (env : Scope := #[]) : Prop :=
  match e with
  | .ref index => env[index]? = some r
  | .refl t => ∃ a, Names t a ∧ r = .ofRoute (.refl a)
  | .ua a b f g => ∃ h : IsEquiv a.code b.code f g, r = .ofRoute (.ua (.ofProof h))
  | .iso t u f g => ∃ a, Names t a ∧ ∃ b, Names u b ∧
      ∃ h : ByConversion (probe a) (probe b) f g, r = .ofRoute (.ua h.equiv)
  | .toggle t f =>
    ∃ a, Names t a ∧ ∃ h : HasType [] f (a.arr Word.bitCode),
      r = .ofRoute (Word.togglePath (.ofTyped h))
  | .swap t u => ∃ a, Names t a ∧ ∃ b, Names u b ∧ r = .ofRoute (.swap a b)
  | .assoc t u v => ∃ a, Names t a ∧ ∃ b, Names u b ∧ ∃ c, Names v c ∧
      r = .ofRoute (.assoc a b c)
  | .reverse p => ∃ x, Derives p x env ∧ r = x.reverse
  | .prod p q => ∃ x, Derives p x env ∧ ∃ y, Derives q y env ∧ r = x.prod y
  | .trans p q =>
    ∃ x, Derives p x env ∧ ∃ y, Derives q y env ∧ ∃ h : x.target = y.source, r = x.trans y h
  | .block n p => ∃ x, Derives p x env ∧ r = x.block n

end Jihoo.Proof
