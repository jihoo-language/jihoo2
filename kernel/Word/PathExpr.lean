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

def Domain.enumerate : (d : Domain) → Enumeration d.code
  | .bit => Word.bits
  | .prod a b => a.enumerate.prod b.enumerate
  | .lines a => a.enumerate.lines

inductive Expr where
  | refl (a : Tm)
  | ua (a b : Domain) (forward backward : Tm)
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

def Names (t : Tm) (a : Code) := HasType [] t (.univ a.level) ∧ Conv t a.ty

/-- A declarative specification of the permissible derivations.
    In particular the middle types of a composite must coincide after
    normalization. Each finite equivalence must restore all typed terms. -/
def Derives : Expr → Checked → Prop
  | .refl t, r => ∃ a, Names t a ∧ r = .ofRoute (.refl a)
  | .ua a b f g, r => ∃ h : IsEquiv a.code b.code f g, r = .ofRoute (.ua (.ofProof h))
  | .toggle t f, r =>
    ∃ a, Names t a ∧ ∃ h : HasType [] f (a.arr Word.bitCode),
      r = .ofRoute (Word.togglePath (.ofTyped h))
  | .swap t u, r => ∃ a, Names t a ∧ ∃ b, Names u b ∧ r = .ofRoute (.swap a b)
  | .assoc t u v, r => ∃ a, Names t a ∧ ∃ b, Names u b ∧ ∃ c, Names v c ∧
      r = .ofRoute (.assoc a b c)
  | .reverse p, r => ∃ x, Derives p x ∧ r = x.reverse
  | .prod p q, r => ∃ x, Derives p x ∧ ∃ y, Derives q y ∧ r = x.prod y
  | .trans p q, r =>
    ∃ x, Derives p x ∧ ∃ y, Derives q y ∧ ∃ h : x.target = y.source, r = x.trans y h
  | .block n p, r => ∃ x, Derives p x ∧ r = x.block n

end Jihoo.Proof
