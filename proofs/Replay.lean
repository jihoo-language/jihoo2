import Witnesses
import Extents

namespace FVDD

-- Kernel reduction checks all sixteen Jihoo-generated proof terms. The
-- observed bit is reported by the executable, the expected bit by the spec.
set_option maxHeartbeats 4000000 in
theorem replay (sx sy product credit : Bool) :
    let expected := (product || sx) && (!credit || (if product then sx || sy else sy))
    observed sx sy product credit = expected ∧
      proves (witness sx sy product credit) (claim sx sy product credit) = expected := by
  cases sx <;> cases sy <;> cases product <;> cases credit <;> decide +kernel

-- The proof table is independent of the magnitudes of the two offsets.
-- This gives a proof for every feasible pair at machine width.
theorem witness_covers (sx sy product : Bool) (extra slack : UInt64)
    (h : feasible sx sy product extra slack) :
    covers (witness sx sy product (decide (slack < extra))) sx sy product extra slack := by
  by_cases hle : extra ≤ slack
  · have hn : ¬ slack < extra := Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hle)
    simp [covers, hle, hn, (replay sx sy product false).2]
    simpa [feasible, hle] using h
  · have hlt : slack < extra := Nat.not_le.mp (fun n => hle (UInt64.le_iff_toNat_le.mpr n))
    simp [covers, hle, hlt, (replay sx sy product true).2]
    simp [feasible, hle] at h
    exact ⟨h.2.2, h.1, h.2.1⟩

theorem feasible_iff (sx sy product : Bool) (extra slack : UInt64) :
    feasible sx sy product extra slack = true ↔
      ∀ x y n : Nat, Guard sx x n → Guard sy y n →
        (if product then x * y else x * n + y) + extra.toNat ≤ n * n + slack.toNat := by
  constructor
  · intro h
    exact covers_sound _ _ _ _ _ _ (witness_covers _ _ _ _ _ h)
  · intro all
    cases h : feasible sx sy product extra slack with
    | true => rfl
    | false =>
      obtain ⟨x, y, n, hx, hy, bad⟩ := counterexample _ _ _ _ _ h
      exact False.elim (Nat.not_le.mpr bad (all x y n hx hy))

end FVDD
