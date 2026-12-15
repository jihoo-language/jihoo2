import Word.PathExpr

namespace Jihoo.Proof
open Kan

inductive Part where
  | left | right | body
  deriving Repr, DecidableEq

inductive Error where
  | type (position : Nat) (why : Failure)
  | equivalence (why : EquivError)
  | predicate (why : Failure)
  | middle (firstTarget secondSource : Tm)
  | inside (part : Part) (why : Error)
  deriving Repr, DecidableEq

variable {α β ε δ : Type}

theorem bind_ok {r : Except ε α} {k : α → Except ε β} {y : β} :
    (r >>= k) = .ok y ↔ ∃ x, r = .ok x ∧ k x = .ok y := by
  cases r <;> simp [Bind.bind, Except.bind]

theorem mapped_ok {r : Except ε α} {f : ε → δ} {x : α} :
    r.mapError f = .ok x ↔ r = .ok x := by
  cases r <;> simp [Except.mapError]

theorem pure_ok {x y : α} : (pure x : Except ε α) = .ok y ↔ y = x :=
  ⟨fun e => (Except.ok.inj e).symm, fun e => e ▸ rfl⟩

theorem success {r : Except ε α} : r.isOk ↔ ∃ x, r = .ok x := by
  cases r <;> simp [Except.isOk, Except.toBool]

private def resolve (i : Nat) (t : Tm) : Except Error Code :=
  (Code.ofType t).mapError (.type i)

private theorem resolve_ok {i : Nat} {t : Tm} {a : Code} :
    resolve i t = .ok a ↔ Names t a := mapped_ok.trans Code.ofType_eq

private def join (p q : Checked) : Except Error Checked :=
  if h : p.target = q.source then .ok (p.trans q h)
  else .error (.middle p.target.ty q.source.ty)

private theorem join_ok {p q r : Checked} :
    join p q = .ok r ↔ ∃ h : p.target = q.source, r = p.trans q h := by
  unfold join
  split
  · rename_i h
    exact ⟨fun e => ⟨h,(Except.ok.inj e).symm⟩,fun ⟨_,e⟩ => congrArg Except.ok e.symm⟩
  · rename_i n
    exact ⟨fun h => (by cases h),fun ⟨h,_⟩ => (n h).elim⟩

namespace Expr

def infer : Expr → Except Error Checked
  | .refl a => do
    let x ← resolve 0 a
    return .ofRoute (.refl x)
  | .ua a b f g => do
    let p ← (Route.verify a.enumerate b.enumerate f g).mapError Error.equivalence
    return .ofRoute p
  | .toggle t f => do
    let a ← resolve 0 t
    let p ← (Word.checkToggle a f).mapError Error.predicate
    return .ofRoute p
  | .swap a b => do
    let x ← resolve 0 a
    let y ← resolve 1 b
    return .ofRoute (.swap x y)
  | .assoc a b c => do
    let x ← resolve 0 a
    let y ← resolve 1 b
    let z ← resolve 2 c
    return .ofRoute (.assoc x y z)
  | .reverse p => do
    let x ← p.infer.mapError (.inside .body)
    return x.reverse
  | .prod p q => do
    let x ← p.infer.mapError (.inside .left)
    let y ← q.infer.mapError (.inside .right)
    return x.prod y
  | .trans p q => do
    let x ← p.infer.mapError (.inside .left)
    let y ← q.infer.mapError (.inside .right)
    join x y
  | .block n p => do
    let x ← p.infer.mapError (.inside .body)
    return x.block n

private theorem wrap {P : Prop} {f : P → α} {g : α → β} {y : β} :
    (∃ x, (∃ h, x = f h) ∧ y = g x) ↔ ∃ h, y = g (f h) := by
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩; exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩; exact ⟨_,⟨h,rfl⟩,rfl⟩

/-- Every accepted path follows the rules, and every derivation has
    exactly the endpoints and action returned by inference. -/
theorem infer_eq (e : Expr) (r : Checked) : e.infer = .ok r ↔ Derives e r := by
  induction e generalizing r <;>
    simp only [infer, bind_ok, mapped_ok, resolve_ok, pure_ok, join_ok,
      Route.verify_eq, Word.checkToggle_eq, Derives, wrap, *]

theorem infer_iff (e : Expr) : e.infer.isOk ↔ ∃ r, Derives e r := by
  simp only [success,infer_eq]

theorem unique {e : Expr} {p q : Checked} (hp : Derives e p) (hq : Derives e q) : p = q :=
  Except.ok.inj (((e.infer_eq _).mpr hp).symm.trans ((e.infer_eq _).mpr hq))

end Expr
end Jihoo.Proof
