import Typing

/- The meaning of a judgment is independent of the checking algorithm.
   Variables are names, and a free name ranges over all naturals. -/
namespace FVDD

abbrev Env := UInt64 → Nat

def put (ρ : Env) (x : UInt64) (v : Nat) : Env :=
  fun y => if y = x then v else ρ y

def eval (ρ : Env) : Expr → Nat
  | .Var x => ρ x
  | .Num n => n.toNat
  | .Add a b => eval ρ a + eval ρ b
  | .Mul a b => eval ρ a * eval ρ b

def Holds (ρ : Env) : Ty → Prop
  | .EqNat a b => eval ρ a = eval ρ b
  | .Le a b => eval ρ a ≤ eval ρ b
  | .Arrow a b => Holds ρ a → Holds ρ b
  | .Pi x b => ∀ n : Nat, Holds (put ρ x n) b

def Models (ρ : Env) : Ctx → Prop
  | .Empty => True
  | .Bind t g => Holds ρ t ∧ Models ρ g

def Sound (g : Ctx) (p : Term) (t : Ty) : Prop :=
  check g p t = true → ∀ ρ, Models ρ g → Holds ρ t

theorem shadow (ρ : Env) (x : UInt64) (n m : Nat) :
    put (put ρ x n) x m = put ρ x m := by
  funext k
  by_cases h : k = x <;> simp [put, h]

theorem commute (ρ : Env) (x y : UInt64) (n m : Nat) (hy : y ≠ x) :
    put (put ρ x n) y m = put (put ρ y m) x n := by
  funext k
  by_cases h : k = y
  · simp [h, put, hy]
  · simp [h, put]

theorem absent_eval (a : Expr) (x : UInt64) (h : absent a x) (ρ : Env) (n : Nat) :
    eval (put ρ x n) a = eval ρ a := by
  induction a with
  | Num => rfl
  | Var y =>
    simp [absent] at h
    simp [eval, put, h]
  | Add a b ha hb | Mul a b ha hb =>
    simp [absent] at h
    simp [eval, ha h.1, hb h.2]

theorem fresh_holds (t : Ty) (x : UInt64) (h : fresh t x) (ρ : Env) (v : Nat) :
    Holds (put ρ x v) t ↔ Holds ρ t := by
  induction t generalizing ρ with
  | EqNat a b | Le a b =>
    simp [fresh] at h
    simp [Holds, absent_eval a x h.1, absent_eval b x h.2]
  | Arrow a b ha hb =>
    simp [fresh] at h
    simp [Holds, ha h.1, hb h.2]
  | Pi y b ih =>
    by_cases hy : y = x
    · simp [Holds, hy, shadow]
    · simp [fresh, hy] at h
      simp only [Holds, commute ρ x y v _ hy, ih h]

theorem independent_models (g : Ctx) (x : UInt64) (h : independent g x)
    (ρ : Env) (hg : Models ρ g) (n : Nat) : Models (put ρ x n) g := by
  induction g with
  | Empty => trivial
  | Bind t rest ih =>
    simp [independent] at h
    exact ⟨(fresh_holds t x h.1 ρ n).mpr hg.1, ih h.2 hg.2⟩

theorem member_holds (g : Ctx) (t : Ty) (h : member g t)
    (ρ : Env) (hg : Models ρ g) : Holds ρ t := by
  induction g with
  | Empty => contradiction
  | Bind a rest ih =>
    simp [member] at h
    rcases h with rfl | h
    · exact hg.1
    · exact ih h hg.2

theorem eval_replace (a : Expr) (x : UInt64) (e : Expr) (ρ : Env) :
    eval ρ (replace a x e) = eval (put ρ x (eval ρ e)) a := by
  induction a with
  | Num => rfl
  | Var y => by_cases h : y = x <;> simp [h, replace, eval, put]
  | Add a b ha hb | Mul a b ha hb => simp [replace, eval, ha, hb]

theorem holds_subst (t : Ty) (x : UInt64) (e : Expr) (h : safe_subst t x e) (ρ : Env) :
    Holds ρ (subst t x e) ↔ Holds (put ρ x (eval ρ e)) t := by
  induction t generalizing ρ with
  | EqNat | Le => simp [subst, Holds, eval_replace]
  | Arrow a b ha hb =>
    simp [safe_subst] at h
    simp [subst, Holds, ha h.1, hb h.2]
  | Pi y b ih =>
    by_cases hy : y = x
    · simp [hy, subst, Holds, shadow]
    · simp [safe_subst, hy] at h
      simp [subst, hy, Holds, ih h.2, absent_eval e y h.1, commute ρ x y _ _ hy]

theorem Derives.holds {g p t} (d : Derives g p t) (ρ : Env) (hg : Models ρ g) :
    Holds ρ t := by
  induction d generalizing ρ with
  | hyp h => exact member_holds _ _ h ρ hg
  | lam _ ih => exact fun ha => ih ρ ⟨ha, hg⟩
  | app _ _ hf ha => exact (hf ρ hg) (ha ρ hg)
  | abs hx _ ih => exact fun n => ih _ (independent_models _ _ hx ρ hg n)
  | inst _ hs ih => exact (holds_subst _ _ _ hs ρ).mpr ((ih ρ hg) _)
  | refl => rfl
  | transport _ hl hr _ he ha =>
    apply (holds_subst _ _ _ hr ρ).mpr
    have same := he ρ hg
    simp only [Holds] at same
    rw [← same]
    exact (holds_subst _ _ _ hl ρ).mp (ha ρ hg)

theorem check_sound (g : Ctx) (p : Term) (t : Ty) : Sound g p t := by
  intro h
  exact ((check_iff g p t).mp h).holds

-- The certificate here is an arbitrary Kernel 0 term, and its assumptions
-- must hold at the valuation used for the inequality.
theorem bound_sound (premises : Ctx) (certificate : Term) (demand supply : Expr)
    (ok : check premises certificate (.Le demand supply) = true)
    (ρ : Env) (valid : Models ρ premises) : eval ρ demand ≤ eval ρ supply :=
  check_sound _ _ _ ok ρ valid

theorem no_false (p : Term) : check .Empty p (.EqNat (.Num 0) (.Num 1)) = false := by
  cases h : check .Empty p (.EqNat (.Num 0) (.Num 1)) with
  | false => rfl
  | true =>
    have bad := check_sound _ _ _ h (fun _ => 0) trivial
    simp [Holds, eval] at bad

end FVDD
