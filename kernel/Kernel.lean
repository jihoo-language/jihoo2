import Kernel.Path
import Kernel.Decision

namespace Jihoo

/-- Check before evaluation. In particular, projection cannot hide an
    ill-typed field. Return the full normal form at the original goal. -/
def evaluate (goal candidate : Tm) :
    Result { u // Steps candidate u ∧ HasType [] u goal ∧ u.normal ∧ Value u } := do
  let ⟨_, _, ht⟩ ← check goal candidate
  let v := normalize candidate (ht.normalizes .nil)
  have hu := ht.preserveSteps .nil v.property.1
  return ⟨v.val, v.property.1, hu, v.property.2, progress hu (Tm.normal_halt v.property.2)⟩

theorem evaluate_iff (goal candidate : Tm) :
    (evaluate goal candidate).isOk ↔ HasType [] candidate goal := by
  rw [← check_iff]
  unfold evaluate
  cases check goal candidate with
  | error => rfl
  | ok r => cases r; rfl

/-- Exact output specification, including the returned term. -/
theorem evaluate_eq {a t u : Tm} :
    (evaluate a t).map Subtype.val = .ok u ↔ HasType [] t a ∧ Steps t u ∧ u.normal := by
  have ok := evaluate_iff a t
  cases e : evaluate a t with
  | error =>
    rw [e] at ok
    rw [← ok]
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | ok v =>
    have ht := ok.mp (by rw [e]; rfl)
    change Except.ok (ε := Failure) v.val = .ok u ↔ _
    constructor
    · rintro h
      cases h
      exact ⟨ht, v.property.1, v.property.2.2.1⟩
    · rintro ⟨_, path, done⟩
      exact congrArg Except.ok
        ((v.property.1.confluent path).normal v.property.2.2.1 done)

/-- A checked normal form can be reused on any face or diagonal. -/
theorem evaluate_dsub {a t u : Tm} (h : (evaluate a t).map Subtype.val = .ok u)
    (θ : Nat → Dim) :
    (evaluate (a.dsub θ) (t.dsub θ)).map Subtype.val = .ok (u.dsub θ) := by
  obtain ⟨typed, path, done⟩ := evaluate_eq.mp h
  exact evaluate_eq.mpr ⟨typed.dsub θ, path.map _ fun p => p.dsub θ, by rwa [Tm.normal_dsub]⟩

theorem reject_false (i : Nat) (t : Tm) :
    (check (.pi (.univ i) (.var 0)) t).isOk = false :=
  Bool.eq_false_iff.mpr fun h => consistency i t (check_sound h).2

end Jihoo
