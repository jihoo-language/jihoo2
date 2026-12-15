import Kernel.Kan
import Kernel.Runtime
import Kernel.Compose
import Kernel.System
import Kernel.Transport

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

/-- Check both inputs, then run with all dimension operations and
    annotations erased. The proof of termination is absent at runtime. -/
def execute (goal candidate : Tm) : Result Run := do
  let ⟨_, _, h⟩ ← check goal candidate
  return (candidate.erase.eval (h.erased_normalizes .nil)).val

theorem execute_iff (a t : Tm) : (execute a t).isOk ↔ HasType [] t a := by
  rw [← check_iff]
  unfold execute
  cases check a t with
  | error => rfl
  | ok v => cases v; rfl

/-- Both pipelines return the same error or exactly the same erased value. -/
theorem execute_correct (a t : Tm) :
    execute a t = (evaluate a t).map fun v => v.val.erase := by
  unfold execute evaluate
  cases check a t with
  | error => rfl
  | ok v =>
    obtain ⟨_, _, ht⟩ := v
    let u := normalize t (ht.normalizes .nil)
    let runtime := t.erase.eval (ht.erased_normalizes .nil)
    have h := ht.preserveSteps .nil u.property.1
    have target : t.erase.Produces u.val.erase :=
      ⟨u.property.1.erase, by rw [← Run.embed_normal]; exact h.erase_normal u.property.2⟩
    exact congrArg Except.ok (runtime.property.unique target)

theorem execute_produces {a t : Tm} (h : HasType [] t a) :
    ∃ v, execute a t = .ok v ∧ t.erase.Produces v := by
  unfold execute
  have ok := check_complete h
  cases e : check a t with
  | error => rw [e] at ok; contradiction
  | ok r =>
    obtain ⟨_, _, ht⟩ := r
    exact ⟨_, rfl, (t.erase.eval (ht.erased_normalizes .nil)).property⟩

/-- The types at the two ends can differ. Both programs still produce
    the same erased normal form. -/
theorem HasPath.execute_eq {a x y p : Tm} (h : HasPath [] a x y p) :
    execute (a.dinst Dim.zero) x = execute (a.dinst Dim.one) y := by
  obtain ⟨u, left, pu⟩ := execute_produces h.left.1
  obtain ⟨v, right, pv⟩ := execute_produces h.right.1
  have eq := pu.1.conv.symm.trans (h.erase.trans pv.1.conv)
  have same : u = v := Run.embed_inj
    (eq.normal (by rw [Run.embed_normal]; exact pu.2) (by rw [Run.embed_normal]; exact pv.2))
  rw [left, right, same]

theorem Kan.Code.read_evaluate (a : Kan.Code) (t : Tm) :
    (a.read t).map Subtype.val = (evaluate a.ty t).map Subtype.val := by
  unfold Kan.Code.read evaluate
  cases check a.ty t with
  | error => rfl
  | ok h => cases h; rfl

/-- Running the lowered transport erases dimensions and type annotations.
    Its output is the erasure of the value specified by the path. -/
theorem Kan.Route.execute_transport {a b : Kan.Code} (p : Kan.Route a b)
    {t : Tm} {x : a.Elem} (h : a.read t = .ok x) :
    execute b.ty (.app p.lower.term t) = .ok (Kan.Code.family.transport p.path x).val.erase := by
  rw [execute_correct]
  have e := b.read_evaluate (.app p.lower.term t)
  rw [p.lower_correct h] at e
  generalize evaluate b.ty (.app p.lower.term t) = result at e ⊢
  cases result <;> simp [Except.map] at e ⊢
  rw [e]

theorem Kan.Route.execute_iff {a b : Kan.Code} (p : Kan.Route a b) (t : Tm) (r : Run) :
    execute b.ty (.app p.lower.term t) = .ok r ↔
      ∃ x, a.read t = .ok x ∧ (Kan.Code.family.transport p.path x).val.erase = r := by
  constructor
  · intro ok
    have h := (p.lower.apply_iff t).mp ((Jihoo.execute_iff _ _).mp (by rw [ok]; rfl))
    have e := (a.read_eq (a.reduce t h)).mpr ⟨h,(a.reduces h).conv⟩
    exact ⟨_,e,Except.ok.inj ((p.execute_transport e).symm.trans ok)⟩
  · rintro ⟨_,e,rfl⟩
    exact p.execute_transport e

theorem reject_false (i : Nat) (t : Tm) :
    (check (.pi (.univ i) (.var 0)) t).isOk = false :=
  Bool.eq_false_iff.mpr fun h => consistency i t (check_sound h).2

end Jihoo
