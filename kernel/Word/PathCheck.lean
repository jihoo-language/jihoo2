import Word.PathExpr

namespace Jihoo.Proof
open Kan

inductive Part where
  | left | right | body
  deriving Repr, DecidableEq

inductive Error where
  | unknown (index : Nat)
  | type (position : Nat) (why : Failure)
  | equivalence (why : EquivError)
  | symbolic (why : SymbolicError)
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

private def lookup (env : Scope) (index : Nat) : Except Error Checked :=
  match env[index]? with
  | some p => .ok p
  | none => .error (.unknown index)

private theorem lookup_ok {env : Scope} {index : Nat} {r : Checked} :
    lookup env index = .ok r ↔ env[index]? = some r := by
  unfold lookup
  cases env[index]? <;> simp

namespace Expr

def infer (e : Expr) (env : Scope := #[]) : Except Error Checked :=
  match e with
  | .ref index => lookup env index
  | .refl a => do
    let x ← resolve 0 a
    return .ofRoute (.refl x)
  | .ua a b f g => do
    let p ← (Route.verify a.enumerate b.enumerate f g).mapError Error.equivalence
    return .ofRoute p
  | .iso t u f g => do
    let a ← resolve 0 t
    let b ← resolve 1 u
    let p ← (Route.symbolic (probe a) (probe b) f g).mapError Error.symbolic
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
    let x ← (p.infer env).mapError (.inside .body)
    return x.reverse
  | .prod p q => do
    let x ← (p.infer env).mapError (.inside .left)
    let y ← (q.infer env).mapError (.inside .right)
    return x.prod y
  | .trans p q => do
    let x ← (p.infer env).mapError (.inside .left)
    let y ← (q.infer env).mapError (.inside .right)
    join x y
  | .block n p => do
    let x ← (p.infer env).mapError (.inside .body)
    return x.block n

private theorem wrap {P : Prop} {f : P → α} {g : α → β} {y : β} :
    (∃ x, (∃ h, x = f h) ∧ y = g x) ↔ ∃ h, y = g (f h) := by
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩; exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩; exact ⟨_,⟨h,rfl⟩,rfl⟩

/-- Every accepted path follows the rules, and every derivation has
    exactly the endpoints and action returned by inference. -/
theorem infer_eq (e : Expr) (r : Checked) (env : Scope := #[]) :
    e.infer env = .ok r ↔ Derives e r env := by
  induction e generalizing r <;>
    simp only [infer, bind_ok, mapped_ok, lookup_ok, resolve_ok, pure_ok, join_ok,
      Route.verify_eq, Route.symbolic_eq, Word.checkToggle_eq, Derives, wrap, *]

theorem infer_iff (e : Expr) (env : Scope := #[]) :
    (e.infer env).isOk ↔ ∃ r, Derives e r env := by
  simp only [success,infer_eq]

theorem unique {e : Expr} {p q : Checked} {env : Scope}
    (hp : Derives e p env) (hq : Derives e q env) : p = q :=
  Except.ok.inj (((e.infer_eq _ env).mpr hp).symm.trans ((e.infer_eq _ env).mpr hq))

/-- Expand references to earlier, already expanded definitions.
    A missing index remains a free reference and fails in the empty
    scope. This operation specifies the meaning of sharing. -/
def expand (lib : Array Expr) : Expr → Expr
  | .ref i => lib[i]?.getD (.ref i)
  | .reverse p => .reverse (p.expand lib)
  | .trans p q => .trans (p.expand lib) (q.expand lib)
  | .prod p q => .prod (p.expand lib) (q.expand lib)
  | .block n p => .block n (p.expand lib)
  | e => e

end Expr

/-- Relate a table of checked definitions to an expanded library.
    The library is needed only in the proof. -/
structure Scope.Realizes (env : Scope) (lib : Array Expr) : Prop where
  size : env.size = lib.size
  entry : ∀ i : Nat, lib[i]?.map (fun (e : Expr) => e.infer) = env[i]?.map Except.ok

namespace Scope.Realizes
variable {env : Scope} {lib : Array Expr}

theorem empty : Realizes #[] #[] := ⟨rfl, fun i => by simp⟩

theorem expand (h : Realizes env lib) (e : Expr) :
    (e.expand lib).infer = e.infer env := by
  induction e with
  | ref i =>
    have v := h.entry i
    rw [Expr.expand, Expr.infer, lookup]
    cases a : lib[i]? <;> cases b : env[i]? <;> simp [a,b] at v ⊢
    · simp [Expr.infer, lookup]
    · exact v
  | _ => simp only [Expr.expand, Expr.infer, *]

-- Distinguish the old entries, the new entry and the out-of-bounds
-- case constructively.
private theorem index_push {xs : Array α} {x : α} {i : Nat} :
    (xs.push x)[i]? = if i = xs.size then some x else xs[i]? := by
  rcases Nat.lt_or_ge i xs.size with lt | ge
  · rw [ite_eq_right (Nat.ne_of_lt lt), Array.getElem?_push_lt lt, getElem?_pos xs i lt]
  rcases Nat.eq_or_lt_of_le ge with eq | gt
  · rw [← eq, ite_eq_left rfl]
    exact Array.getElem?_push_size
  · rw [ite_eq_right (Nat.ne_of_gt gt),Array.getElem?_eq_none (by rw [Array.size_push]; exact gt),
        Array.getElem?_eq_none ge]

theorem push (h : Realizes env lib) {e : Expr} {c : Checked}
    (ok : e.infer env = .ok c) : Realizes (env.push c) (lib.push (e.expand lib)) := by
  constructor
  · simp [h.size]
  · intro i
    rw [index_push, index_push, h.size]
    split
    · simp only [Option.map_some,h.expand,ok]
    · exact h.entry i

end Scope.Realizes
end Jihoo.Proof
