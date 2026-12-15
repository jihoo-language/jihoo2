/-! A universe level is a maximum of a constant and finitely many
parameter offsets. Equality must hold for every assignment, including
assignments larger than every constant mentioned in a declaration. -/
namespace Jihoo.Higher

structure Level where
  floor : Nat
  vars : List (Nat × Nat)
  deriving Repr, DecidableEq

namespace Level
instance (n : Nat) : OfNat Level n := ⟨⟨n,[]⟩⟩
def param (i : Nat) : Level := ⟨0,[(i,0)]⟩
def plus (u : Level) (d : Nat) : Level :=
  ⟨u.floor+d, u.vars.map fun (i,k) => (i,k+d)⟩
def succ (u : Level) := u.plus 1
def join (u v : Level) : Level := ⟨max u.floor v.floor, u.vars ++ v.vars⟩

private def read (ρ : Nat → Nat) (n : Nat) : List (Nat × Nat) → Nat
  | [] => n
  | (i,k) :: xs => max (ρ i + k) (read ρ n xs)

def eval (u : Level) (ρ : Nat → Nat) := read ρ u.floor u.vars

private theorem read_le {ρ : Nat → Nat} {n m : Nat} {xs : List (Nat × Nat)} :
    read ρ n xs ≤ m ↔ n ≤ m ∧ ∀ x ∈ xs, ρ x.1 + x.2 ≤ m := by
  induction xs with
  | nil => simp [read]
  | cons a _ ih =>
    cases a
    simp only [read, Nat.max_le, ih, List.forall_mem_cons, and_left_comm]

theorem eval_le {u : Level} {ρ : Nat → Nat} {m : Nat} :
    u.eval ρ ≤ m ↔ u.floor ≤ m ∧ ∀ x ∈ u.vars, ρ x.1 + x.2 ≤ m := read_le

theorem eval_param (i : Nat) (ρ : Nat → Nat) : (param i).eval ρ = ρ i := by
  simp [param,eval,read]

theorem eval_plus (u : Level) (d : Nat) (ρ : Nat → Nat) :
    (u.plus d).eval ρ = u.eval ρ + d := by
  obtain ⟨n,xs⟩ := u
  simp only [eval, plus]
  induction xs with
  | nil => rfl
  | cons a _ ih =>
    cases a
    simp only [List.map_cons, read, ih, ← Nat.add_assoc, Nat.add_max_add_right]

theorem eval_join (u v : Level) (ρ : Nat → Nat) :
    (u.join v).eval ρ = max (u.eval ρ) (v.eval ρ) := by
  suffices h : ∀ m, (u.join v).eval ρ ≤ m ↔ max (u.eval ρ) (v.eval ρ) ≤ m from
    Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))
  intro m
  simp only [eval_le, join, Nat.max_le, List.forall_mem_append]
  simp only [and_assoc, and_left_comm]

private def instVars (us : List Level) (n : Nat) : List (Nat × Nat) → Level
  | [] => ⟨n,[]⟩
  | (i,k) :: xs => ((us.getD i 0).plus k).join (instVars us n xs)

def inst (us : List Level) (u : Level) : Level := instVars us u.floor u.vars

theorem eval_inst (us : List Level) (u : Level) (ρ : Nat → Nat) :
    (u.inst us).eval ρ = u.eval (fun i => (us.getD i 0).eval ρ) := by
  obtain ⟨n,xs⟩ := u
  change (instVars us n xs).eval ρ = read _ n xs
  induction xs with
  | nil => rfl
  | cons a _ ih =>
    cases a
    rw [instVars,eval_join,eval_plus,ih,read]

private def Below (u v : Level) :=
  u.floor ≤ v.eval (fun _ => 0) ∧ ∀ x ∈ u.vars,
    ∃ y ∈ v.vars, x.1 = y.1 ∧ x.2 ≤ y.2

private instance (u v : Level) : Decidable (Below u v) := by unfold Below; infer_instance

private theorem below_iff {u v : Level} :
    Below u v ↔ ∀ ρ, u.eval ρ ≤ v.eval ρ := by
  constructor
  · rintro ⟨lo,h⟩ ρ
    obtain ⟨a,b⟩ := eval_le.mp (Nat.le_refl (v.eval ρ))
    refine eval_le.mpr ⟨Nat.le_trans lo (eval_le.mpr ⟨a,?_⟩),?_⟩
    · intro x hx
      have := b x hx
      omega
    · intro x hx
      obtain ⟨y,hy,e,k⟩ := h x hx
      rw [e]
      exact Nat.le_trans (Nat.add_le_add_left k _) (b y hy)
  · intro h
    refine ⟨(eval_le.mp (h _)).1,?_⟩
    intro x hx
    let n := v.eval (fun _ => 0)
    let ρ := fun i => if i = x.1 then n+1 else 0
    have big := (eval_le.mp (h ρ)).2 x hx
    rw [show ρ x.1 = n+1 from ite_eq_left rfl] at big
    obtain ⟨a,b⟩ := eval_le.mp (Nat.le_refl n)
    apply Decidable.byContradiction
    intro old
    have bound : v.eval ρ ≤ n + x.2 := by
      refine eval_le.mpr ⟨by omega,?_⟩
      intro y hy
      have small := b y hy
      unfold ρ
      split
      · rename_i e
        have : ¬ x.2 ≤ y.2 := fun k => old ⟨y,hy,e.symm,k⟩
        omega
      · omega
    omega

def Same (u v : Level) := ∀ ρ, u.eval ρ = v.eval ρ

theorem same_iff (u v : Level) : Same u v ↔ Below u v ∧ Below v u := by
  rw [below_iff, below_iff]
  exact ⟨fun h => ⟨fun ρ => Nat.le_of_eq (h ρ),fun ρ => Nat.le_of_eq (h ρ).symm⟩,
    fun ⟨a,b⟩ ρ => Nat.le_antisymm (a ρ) (b ρ)⟩

instance (u v : Level) : Decidable (Same u v) :=
  decidable_of_iff _ (same_iff u v).symm

theorem Same.inst {u v : Level} (h : Same u v) (us : List Level) :
    Same (u.inst us) (v.inst us) := by
  intro ρ
  rw [eval_inst,eval_inst]
  exact h _

def Agree (us vs : List Level) :=
  us.length = vs.length ∧ ∀ p ∈ us.zip vs, Same p.1 p.2

instance (us vs : List Level) : Decidable (Agree us vs) := by unfold Agree; infer_instance

end Level
end Jihoo.Higher
