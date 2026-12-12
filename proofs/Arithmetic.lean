import Soundness
import NatTheory

namespace FVDD

-- The whole arithmetic context comes from nat.jh. Inserting even one
-- assumption there produces another obligation here.
theorem theory_true (ρ : Env) : Models ρ theory := by
  simp [theory, Models, bind, Holds, reflexive, nonnegative, transitive, monotone,
    add_mono, mul_mono, zero_add, add_zero, add_assoc, mul_comm, succ_mul, le, pi, implies,
    plus, times, eval, put]
  exact ⟨Nat.mul_comm, fun a b => (Nat.succ_mul a b).symm, Nat.add_assoc,
    fun _ _ _ _ => Nat.add_le_add, fun _ _ _ _ => Nat.mul_le_mul, fun _ _ _ => Nat.le_trans⟩

theorem proves_sound (p : Term) (t : Ty) (h : proves p t) (ρ : Env) : Holds ρ t :=
  check_sound theory p t h ρ (theory_true ρ)

theorem no_bad_bound (p : Term) : proves p (.Le (.Num 1) (.Num 0)) = false := by
  cases h : proves p (.Le (.Num 1) (.Num 0)) with
  | false => rfl
  | true =>
    have bad := proves_sound _ _ h (fun _ => 0)
    simp [Holds, eval] at bad

end FVDD
