import Kernel.Kan.Homotopy
import Kernel.Verdict

/-! Connect the universe of sets to the checked calculus. Elements
    are typed normal forms, so equality of elements is decidable.
    Ordinary variables are closed and dimensions can remain symbolic. -/
namespace Jihoo.Kan
open Tm

structure Code where
  ty : Tm
  level : Nat
  typed : HasType [] ty (univ level)
  normal : ty.normal

namespace Code
abbrev Elem (a : Code) := { t : Tm // HasType [] t a.ty ∧ t.normal }

@[ext] theorem ext {a b : Code} (h : a.ty = b.ty) : a = b := by
  obtain ⟨t,i,u,_⟩ := a
  obtain ⟨s,j,v,_⟩ := b
  change t = s at h
  cases h
  cases (u.unique v).univ_inv
  rfl

instance : DecidableEq Code := fun a b =>
  if h : a.ty = b.ty then isTrue (ext h) else isFalse (fun e => h (congrArg ty e))

def ofType (t : Tm) : Result Code := do
  let ⟨i,h⟩ ← inferLevel .nil t
  let v := normalize t (h.normalizes .nil)
  return ⟨v.val, i, h.preserveSteps .nil v.property.1, v.property.2⟩

theorem ofType_eq {t : Tm} {a : Code} :
    ofType t = .ok a ↔ HasType [] t (univ a.level) ∧ Conv t a.ty := by
  unfold ofType
  cases e : inferLevel .nil t with
  | error =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩
      have ok := inferLevel_complete .nil h
      rw [e] at ok; contradiction
  | ok v =>
    obtain ⟨i,h⟩ := v
    let u := normalize t (h.normalizes .nil)
    let b : Code := ⟨u.val,i,h.preserveSteps .nil u.property.1,u.property.2⟩
    change Except.ok (ε := Failure) b = .ok a ↔ _
    constructor
    · intro eq; rw [← Except.ok.inj eq]; exact ⟨h,u.property.1.conv⟩
    · rintro ⟨_,c⟩
      exact congrArg Except.ok (ext ((u.property.1.conv.symm.trans c).normal b.normal a.normal))

variable (a : Code)

def reduce (t : Tm) (h : HasType [] t a.ty) : a.Elem :=
  let v := normalize t (h.normalizes .nil)
  ⟨v.val, h.preserveSteps .nil v.property.1, v.property.2⟩

theorem reduces {t : Tm} (h : HasType [] t a.ty) : Steps t (a.reduce t h).val :=
  (normalize t (h.normalizes .nil)).property.1

def read (t : Tm) : Result a.Elem := do
  let ⟨_,_,h⟩ ← check a.ty t
  return a.reduce t h

theorem read_eq {t : Tm} (x : a.Elem) :
    a.read t = .ok x ↔ HasType [] t a.ty ∧ Conv t x.val := by
  unfold read
  cases e : check a.ty t with
  | error =>
    have n : ¬ HasType [] t a.ty := fun h => by
      have ok := check_complete h
      rw [e] at ok; contradiction
    constructor
    · intro eq; cases eq
    · exact fun h => (n h.1).elim
  | ok r =>
    obtain ⟨_,_,h⟩ := r
    have s := a.reduces h
    change Except.ok (ε := Failure) (a.reduce t h) = .ok x ↔ _
    constructor
    · intro eq; cases eq; exact ⟨h,s.conv⟩
    · rintro ⟨_,c⟩
      exact congrArg Except.ok (Subtype.ext ((s.conv.symm.trans c).normal
        (a.reduce t h).property.2 x.property.2))

def arr (b : Code) := pi a.ty b.ty.wk

abbrev space := Space.codes Elem
abbrev family := Family.decode Elem

end Code

structure Program (a b : Code) where
  term : Tm
  typed : HasType [] term (a.arr b)
  run : a.Elem → b.Elem
  runs : ∀ x, Steps (app term x.val) (run x).val

namespace Program
variable {a b c : Code} (p : Program a b)

theorem apply_typed {t : Tm} (h : HasType [] t a.ty) : HasType [] (app p.term t) b.ty := by
  have e := p.typed.app h
  rwa [inst_wk] at e

theorem apply_iff (t : Tm) :
    HasType [] (app p.term t) b.ty ↔ HasType [] t a.ty := by
  refine ⟨?_,p.apply_typed⟩
  intro h
  obtain ⟨_,⟨_,_,hf,ht,_⟩,_⟩ := premises h
  exact ht.conv (hf.unique p.typed).pi_inv.1 a.typed

def ofTyped {t : Tm} (h : HasType [] t (a.arr b)) : Program a b :=
  let apply := fun x : a.Elem => show HasType [] (app t x.val) b.ty from by
    have e := h.app x.property.1
    rwa [inst_wk] at e
  ⟨t,h,fun x => b.reduce _ (apply x),fun x => b.reduces (apply x)⟩

theorem run_eq {x : a.Elem} {y : b.Elem} (s : Steps (app p.term x.val) y.val) :
    p.run x = y :=
  Subtype.ext (((p.runs x).confluent s).normal (p.run x).property.2 y.property.2)

/-- A program can change its evaluation strategy without changing
    its meaning. Confluence forces the same answer on every input. -/
@[ext] theorem ext {p q : Program a b} (e : p.term = q.term) : p = q := by
  have eq : p.run = q.run := funext fun x => p.run_eq (by rw [e]; exact q.runs x)
  cases p; cases q
  cases e; cases eq
  rfl

def withRun (f : a.Elem → b.Elem) (e : ∀ x, f x = p.run x) : Program a b :=
  ⟨p.term, p.typed, f, fun x => by rw [e]; exact p.runs x⟩

theorem correct {t : Tm} {x : a.Elem} (e : a.read t = .ok x) :
    b.read (app p.term t) = .ok (p.run x) := by
  obtain ⟨h,c⟩ := (a.read_eq _).mp e
  exact (b.read_eq _).mpr ⟨p.apply_typed h,
    (c.map (app p.term) (fun r => .app (.refl _) r)).trans (p.runs x).conv⟩

def identity (a : Code) : Program a a where
  term := lam a.ty (var 0)
  typed := .lam a.typed (.var .here)
  run := id
  runs x := (Par.beta (.refl (var 0)) (.refl x.val)).steps

@[simp] theorem run_id (x : a.Elem) : (identity a).run x = x := rfl

private theorem under {t : Tm} {d : Code} (h : HasType [d.ty] t a.ty.wk) :
    HasType [d.ty] (app p.term.wk t) b.ty.wk := by
  have e := p.typed.weaken.app h
  have shift : b.ty.wk.rename (Tm.lift Nat.succ) = b.ty.wk.wk := by
    simp only [wk, rename_rename]; rfl
  change HasType _ _ ((b.ty.wk.rename (Tm.lift Nat.succ)).inst t) at e
  rwa [shift, inst_wk] at e

private def compose (q : Program b c) :=
  lam a.ty (app q.term.wk (app p.term.wk (var 0)))

theorem trans_step (q : Program b c) (t : Tm) :
    Par (app (p.compose q) t) (app q.term (app p.term t)) := by
  let body := app q.term.wk (app p.term.wk (var 0))
  have e : body.inst t = app q.term (app p.term t) := by
    change app (q.term.wk.inst t) (app (p.term.wk.inst t) t) = _
    rw [inst_wk, inst_wk]
  rw [← e]
  exact .beta (.refl _) (.refl _)

def trans (q : Program b c) : Program a c where
  term := p.compose q
  typed := .lam a.typed (q.under (d := a) (p.under (d := a) (.var .here)))
  run := q.run ∘ p.run
  runs x := (p.trans_step q x.val).steps.trans
    (((p.runs x).map (app q.term) (fun h => .app (.refl _) h)).trans (q.runs _))

@[simp] theorem run_trans (q : Program b c) (x : a.Elem) :
    (p.trans q).run x = q.run (p.run x) := rfl

end Program
end Jihoo.Kan
