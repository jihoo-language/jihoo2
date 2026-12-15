import Kernel.Interval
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

theorem reject_false (i : Nat) (t : Tm) :
    (check (.pi (.univ i) (.var 0)) t).isOk = false :=
  Bool.eq_false_iff.mpr fun h => consistency i t (check_sound h).2

end Jihoo
