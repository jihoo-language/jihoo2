import Kernel.Kan.Parallel

/-! A balanced product holds a power of two independent inputs.
    The action of a checked route on an entire block is certified
    by induction on the depth, without building a truth table. -/
namespace Jihoo.Kan

namespace Code

def block (a : Code) : Nat → Code
  | 0 => a
  | n+1 =>
    let b := a.block n
    b.prod b

private def lo {n : Nat} (i : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨i.val, by rw [Nat.pow_succ]; omega⟩

private def hi {n : Nat} (i : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨2^n + i.val, by rw [Nat.pow_succ]; omega⟩

def form {a : Code} : (n : Nat) → (Fin (2^n) → a.Elem) → (a.block n).Elem
  | 0, f => f ⟨0,by decide⟩
  | n+1, f => pack (form n (f ∘ lo)) (form n (f ∘ hi))

def lookup {a : Code} : (n : Nat) → (a.block n).Elem → Fin (2^n) → a.Elem
  | 0, x, _ => x
  | n+1, x, i =>
    if h : i.val < 2^n then lookup n (unpack x).1 ⟨i.val,h⟩
    else lookup n (unpack x).2 ⟨i.val-2^n,by
      have bound : i.val < 2^n * 2 := by simpa only [Nat.pow_succ] using i.isLt
      omega⟩

variable {a : Code}

private theorem lookup_lo (n : Nat) (x : (a.block (n+1)).Elem) (i : Fin (2^n)) :
    lookup (a := a) (n+1) x (lo i) = lookup n (unpack x).1 i := by
  rw [lookup,dite_eq_left (show (lo i).val < 2^n from i.isLt)]
  rfl

private theorem lookup_hi (n : Nat) (x : (a.block (n+1)).Elem) (i : Fin (2^n)) :
    lookup (a := a) (n+1) x (hi i) = lookup n (unpack x).2 i := by
  have h : ¬ (hi i).val < 2^n := Nat.not_lt.mpr (Nat.le_add_right _ _)
  rw [lookup,dite_eq_right h]
  apply congrArg (lookup n (unpack x).2)
  apply Fin.ext
  simp [hi]

theorem lookup_form (n : Nat) (f : Fin (2^n) → a.Elem) (i : Fin (2^n)) :
    lookup n (form n f) i = f i := by
  induction n with
  | zero =>
    have e : i = ⟨0,by decide⟩ := Fin.ext (by have h : i.val < 1 := i.isLt; change i.val = 0; omega)
    rw [e]; rfl
  | succ n ih =>
    by_cases h : i.val < 2^n
    · have e : i = lo (n := n) ⟨i.val,h⟩ := rfl
      rw [e,lookup_lo,form,unpack_pack,ih]; rfl
    · have bound : i.val < 2^n * 2 := by simpa only [Nat.pow_succ] using i.isLt
      let j : Fin (2^n) := ⟨i.val-2^n,by omega⟩
      have e : i = hi j := Fin.ext (by simp [hi,j]; omega)
      rw [e,lookup_hi,form,unpack_pack,ih]; rfl

theorem form_lookup (n : Nat) (x : (a.block n).Elem) :
    form n (lookup n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [form]
    simp only [Function.comp_def,lookup_lo,lookup_hi,ih]
    exact pack_unpack (a := a.block n) (b := a.block n) x

def blockIso (a : Code) (n : Nat) : Iso (Fin (2^n) → a.Elem) (a.block n).Elem :=
  ⟨form n,lookup n,fun f => funext (lookup_form n f),form_lookup n⟩

end Code

namespace Route
variable {a b : Code} (p : Route a b)

def block : (n : Nat) → Route (a.block n) (b.block n)
  | 0 => p
  | n+1 =>
    let q := block n
    q.prod q

theorem run_block (n : Nat) (f : Fin (2^n) → a.Elem) :
    (p.block n).lower.run (Code.form n f) = Code.form n (p.lower.run ∘ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block, Code.form, Code.form]
    change Code.pack ((p.block n).lower.run _) ((p.block n).lower.run _) = _
    rw [Program.run_first,Program.run_second,ih,ih]
    rfl

end Route
end Jihoo.Kan
