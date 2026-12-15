import Kernel.Decision

namespace Jihoo

/-- Give an explanation on failure and a proof on either branch.
    Only the explanation and success bit survive code generation. -/
inductive Verdict (ε : Type) (P : Prop) where
  | ok (proof : P)
  | error (why : ε) (refuted : ¬ P)

namespace Verdict

variable {ε δ : Type} {P Q : Prop}

def isOk : Verdict ε P → Bool
  | .ok _ => true
  | .error _ _ => false

def problem : Verdict ε P → Option ε
  | .ok _ => none
  | .error e _ => some e

theorem correct (v : Verdict ε P) : v.isOk ↔ P := by
  cases v with
  | ok h => exact ⟨fun _ => h, fun _ => rfl⟩
  | error _ n => exact ⟨fun h => (by cases h), fun h => (n h).elim⟩

def adapt (v : Verdict ε P) (e : P ↔ Q) : Verdict ε Q :=
  match v with
  | .ok h => .ok (e.mp h)
  | .error err n => .error err (fun h => n (e.mpr h))

def mapError (v : Verdict ε P) (f : ε → δ) : Verdict δ P :=
  match v with
  | .ok h => .ok h
  | .error err n => .error (f err) n

def andThen (v : Verdict ε P) (next : P → Verdict ε Q) : Verdict ε (P ∧ Q) :=
  match v with
  | .error err n => .error err (fun h => n h.1)
  | .ok p =>
    match next p with
    | .error err n => .error err (fun h => n h.2)
    | .ok q => .ok ⟨p, q⟩

def all {α : Type} {R : α → Prop} (verify : (x : α) → Verdict ε (R x)) :
    (xs : List α) → Verdict ε (∀ x ∈ xs, R x)
  | [] => .ok (by simp)
  | x :: xs =>
    ((verify x).andThen fun _ => all verify xs).adapt (by simp)

def each {α : Type} {R : α → Prop} (verify : (x : α) → Verdict ε (R x)) :
    (xs : List α) → Verdict (Nat × ε) (∀ x ∈ xs, R x)
  | [] => .ok (by simp)
  | x :: xs =>
    (((verify x).mapError (0, ·)).andThen fun _ =>
      (each verify xs).mapError fun (i, e) => (i+1, e)).adapt (by simp)

end Verdict

def verifyIn {Γ : Ctx} (wf : WellFormed Γ) (a t : Tm) : Verdict Failure (HasType Γ t a) :=
  match e : checkIn wf a t with
  | .ok r => .ok r.property.2
  | .error why => .error why (fun h => by
      have ok := checkIn_complete wf h
      rw [e] at ok; contradiction)

end Jihoo
