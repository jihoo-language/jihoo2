import Arithmetic
import Claims

namespace FVDD

def Guard (strict : Bool) (x n : Nat) : Prop := if strict then x < n else x ≤ n

theorem holds_cut (ρ : Env) (x n : Expr) (strict : Bool) :
    Holds ρ (cut x n strict) ↔ Guard strict (eval ρ x) (eval ρ n) := by
  cases strict <;> simp [Guard, cut, le, plus, Holds, eval, Nat.lt_iff_add_one_le]

theorem holds_budget (ρ : Env) (z s : Expr) (bonus : Bool) :
    Holds ρ (budget z s bonus) ↔ eval ρ z ≤ (if bonus then 1 + eval ρ s else eval ρ s) := by
  cases bonus <;> simp [budget, le, plus, Holds, eval]

theorem claim_sound (p : Term) (sx sy product bonus : Bool)
    (h : proves p (claim sx sy product bonus))
    (x y n z s : Nat) (hx : Guard sx x n) (hy : Guard sy y n)
    (hs : z ≤ (if bonus then 1 + s else s)) :
    (if product then x * y else x * n + y) + z ≤ n * n + s := by
  have ht := proves_sound _ _ h (fun _ => 0)
  cases product <;>
    simp [claim, pi, implies, le, plus, times, Holds, holds_cut, holds_budget, eval, put] at ht ⊢ <;>
    exact ht x y n z s hx hy hs

-- Connect the exact executable gate to the intended inequality, including
-- its machine-width test for one unit of slack.
theorem covers_sound (p : Term) (sx sy product : Bool) (extra slack : UInt64)
    (h : covers p sx sy product extra slack)
    (x y n : Nat) (hx : Guard sx x n) (hy : Guard sy y n) :
    (if product then x * y else x * n + y) + extra.toNat ≤ n * n + slack.toNat := by
  simp only [covers, decide_eq_true_eq] at h
  split at h
  · next hle => exact claim_sound _ _ _ _ _ h x y n _ _ hx hy hle
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hp⟩ := h
    apply claim_sound _ _ _ _ _ hp x y n _ _ hx hy
    simp [UInt64.toNat_add, Nat.add_comm 1]
    exact Nat.mod_le _ _

-- A failed feasibility check always has a witness, even if the offsets
-- are much larger than the values used in the regression.
theorem counterexample (sx sy product : Bool) (extra slack : UInt64)
    (h : feasible sx sy product extra slack = false) :
    ∃ x y n : Nat, Guard sx x n ∧ Guard sy y n ∧
      n * n + slack.toNat < (if product then x * y else x * n + y) + extra.toNat := by
  by_cases bounded : (product || sx) = true
  · have tooLarge : ¬ extra ≤ slack := by
      intro hle
      simp [feasible, bounded, hle] at h
    rw [UInt64.le_iff_toNat_le] at tooLarge
    by_cases gap : slack.toNat + 1 < extra.toNat
    · refine ⟨0, 0, 1, ?_, ?_, ?_⟩ <;> simp [Guard] <;> omega
    · have next : extra = slack + 1 := by
        have lt := extra.toNat_lt
        rw [← UInt64.toNat_inj, UInt64.toNat_add, Nat.mod_eq_of_lt]
        · simp
          omega
        · simp
          omega
      cases product with
      | true =>
        simp [feasible, next] at h
        obtain ⟨rfl, rfl⟩ := h.2
        exact ⟨0, 0, 0, Nat.le_refl 0, Nat.le_refl 0, by simp; omega⟩
      | false =>
        simp at bounded
        subst sx
        simp [feasible, next] at h
        obtain rfl := h.2
        exact ⟨0, 1, 1, Nat.lt_add_one 0, Nat.le_refl 1, by simp; omega⟩
  · simp at bounded
    obtain ⟨rfl, rfl⟩ := bounded
    let n := slack.toNat + 2
    refine ⟨n, slack.toNat + 1, n, Nat.le_refl _, ?_, ?_⟩
    · cases sy <;> simp [Guard, n]
    · simp
      omega

end FVDD
