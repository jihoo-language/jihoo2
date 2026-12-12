import Witnesses
import Extents
import CellAccess

namespace FVDD

-- The proof is built in Jihoo from the same row lemma as the square case.
theorem cell_bound (i j h w : Nat) (hi : i < h) (hj : j < w) : i * w + j < h * w := by
  have checked : proves cellWitness cell := by decide +kernel
  have bound := proves_sound _ _ checked (fun _ => 0)
  simp [cell, pi, implies, le, Holds, holds_cut, Guard, plus, times, eval, put] at bound
  exact bound i j h w hi hj

-- Project the successful read to its index. The shape comparison occurs
-- at 128 bits. The index multiplication and addition occur at 64 bits.
theorem cell_spec (len : Nat) (rows cols i j pos : UInt64) (hlen : len < 2^63) :
    cellAccess len rows cols i j = some pos ↔
      len = rows.toNat * cols.toNat ∧ i < rows ∧ j < cols ∧
      pos.toNat = i.toNat * cols.toNat + j.toNat ∧ pos.toNat < len := by
  have wide : rows.toNat * cols.toNat < 2^128 := by
    have bound := Nat.mul_lt_mul_of_lt_of_lt rows.toNat_lt cols.toNat_lt
    exact bound
  have fit : len < 2^128 := by omega
  simp only [cellAccess, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt wide]
  split
  · next guards =>
      obtain ⟨⟨shape, hi⟩, hj⟩ := guards
      have lt : i.toNat * cols.toNat + j.toNat < len := by
        rw [shape]
        exact cell_bound _ _ _ _ (UInt64.lt_iff_toNat_lt.mp hi) (UInt64.lt_iff_toNat_lt.mp hj)
      have prod : i.toNat * cols.toNat < 2^64 := by omega
      have idx : i.toNat * cols.toNat + j.toNat < 2^64 := by omega
      have offset : (i * cols + j).toNat = i.toNat * cols.toNat + j.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, Nat.mod_eq_of_lt idx]
      constructor
      · intro h
        cases h
        exact ⟨shape, hi, hj, offset, offset ▸ lt⟩
      · rintro ⟨_, _, _, eq, _⟩
        exact congrArg some (UInt64.toNat_inj.mp (offset.trans eq.symm))
  · next guards =>
      constructor
      · intro h
        contradiction
      · rintro ⟨shape, hi, hj, _⟩
        exact False.elim (guards ⟨⟨shape, hi⟩, hj⟩)

end FVDD
