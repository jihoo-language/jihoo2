import Kernel.Kan.Homotopy
import Kernel.Verdict
import Kernel.Closed
import Kernel.Kan.Syntax
import Kernel.Kan.Project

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

def arr (b : Code) := pi a.ty b.ty

theorem input : HasType [a.ty] (var 0) a.ty := by
  have h : HasType [a.ty] (var 0) a.ty.wk := .var .here
  rwa [a.typed.wk_closed] at h

abbrev space := Space.codes Elem
abbrev family := Family.decode Elem

end Code

/-- A cost hint for the optional open conversion pass. A neutral
    function applied to another application can nest both branches
    of a conditional in the normal form. Sibling outputs are independent.
    Stop counting once the hint would disable the shortcut. -/
private def limit := 8

private structure Summary where
  calls : Nat
  fingerprint : UInt64

-- Use ordinary reducible arithmetic so that closed comparisons can
-- also compute in proofs. Distinguish the order of the two subterms.
private def mix (x y : UInt64) := 31 * x + 2 * y + 1

private def appInfo (f x : Tm) (u v : Summary) : Summary :=
  let extra := match f,x with
    | .lam ..,_ => 0
    | _,.app .. => 1
    | _,_ => 0
  ⟨min (limit + 1) (u.calls + v.calls + extra), mix u.fingerprint v.fingerprint⟩

private def pairInfo (u v : Summary) : Summary :=
  ⟨max u.calls v.calls, mix 1 (mix u.fingerprint v.fingerprint)⟩

private def project (i : UInt64) (u : Summary) : Summary :=
  ⟨u.calls, mix i u.fingerprint⟩

-- The fingerprint is a cheap rejection test only. It can ignore
-- annotations and dimensions because a match always checks the terms.
private def summarize : Tm → Summary
  | .var i => ⟨0,i.toUInt64⟩
  | .app f x => appInfo f x (summarize f) (summarize x)
  | .pair x y _ => pairInfo (summarize x) (summarize y)
  | .fst x => project 2 (summarize x)
  | .snd x => project 3 (summarize x)
  | .lam _ x | .dapp x _ | .dlam x => summarize x
  | _ => ⟨0,0⟩

structure Program (a b : Code) where
  term : Tm
  typed : HasType [] term (a.arr b)
  run : a.Elem → b.Elem
  runs : ∀ x, Steps (app term x.val) (run x).val
  form : Thunk (NormalForm term) := ⟨fun _ => normalize term (typed.normalizes .nil)⟩
  info : { s : Summary // s = summarize term } := ⟨_,rfl⟩

namespace Program
variable {a b c : Code} (p : Program a b)

theorem apply_typed {t : Tm} (h : HasType [] t a.ty) : HasType [] (app p.term t) b.ty := by
  have e := p.typed.app h
  rwa [b.typed.inst_closed] at e

theorem apply_iff (t : Tm) :
    HasType [] (app p.term t) b.ty ↔ HasType [] t a.ty := by
  refine ⟨?_,p.apply_typed⟩
  intro h
  obtain ⟨_,⟨_,_,hf,ht,_⟩,_⟩ := premises h
  exact ht.conv (hf.unique p.typed).pi_inv.1 a.typed

def ofTyped {t : Tm} (h : HasType [] t (a.arr b)) : Program a b :=
  let apply := fun x : a.Elem => show HasType [] (app t x.val) b.ty from by
    have e := h.app x.property.1
    rwa [b.typed.inst_closed] at e
  { term := t, typed := h
    run := fun x => b.reduce _ (apply x)
    runs := fun x => b.reduces (apply x) }

theorem run_eq {x : a.Elem} {y : b.Elem} (s : Steps (app p.term x.val) y.val) :
    p.run x = y :=
  Subtype.ext (((p.runs x).confluent s).normal (p.run x).property.2 y.property.2)

private theorem same_info {n : Summary} (x y : { k : Summary // k = n }) : x = y :=
  Subtype.ext (x.property.trans y.property.symm)

private theorem same_normal {t : Tm} (x y : Thunk (NormalForm t)) : x = y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  exact congrArg Thunk.mk (funext fun u => Subtype.ext (normalForm_unique (x u) (y u) (.refl t)))

/-- A program can change its evaluation strategy without changing
    its meaning. Confluence forces the same answer on every input. -/
@[ext] theorem ext {p q : Program a b} (e : p.term = q.term) : p = q := by
  have eq : p.run = q.run := funext fun x => p.run_eq (by rw [e]; exact q.runs x)
  cases p; cases q
  cases e; cases eq
  congr 1
  · apply same_normal
  · apply same_info

/-- Shared programs often refer to the very same syntax tree. Lean
    can skip walking it in that case. The logical test is structural
    equality, including all type annotations and dimensions. -/
def sameTerm {d : Code} (q : Program d c) : Decidable (p.term = q.term) :=
  if h : p.info.val.fingerprint = q.info.val.fingerprint then p.term.sameSyntax q.term
  else .isFalse fun e => h (by rw [p.info.property,q.info.property,e])

theorem target_eq (q : Program a c) (h : p.term = q.term) : b = c := by
  have k : HasType [] p.term (a.arr c) := h.symm ▸ q.typed
  exact Code.ext ((p.typed.unique k).pi_inv.2.normal b.normal c.normal)

theorem source_eq (q : Program c b) (h : p.term = q.term) : a = c := by
  have k : HasType [] p.term (c.arr b) := h.symm ▸ q.typed
  exact Code.ext ((p.typed.unique k).pi_inv.1.normal a.normal c.normal)

def withRun (f : a.Elem → b.Elem) (e : ∀ x, f x = p.run x) : Program a b :=
  ⟨p.term, p.typed, f, (fun x => by rw [e]; exact p.runs x), p.form, p.info⟩

theorem correct {t : Tm} {x : a.Elem} (e : a.read t = .ok x) :
    b.read (app p.term t) = .ok (p.run x) := by
  obtain ⟨h,c⟩ := (a.read_eq _).mp e
  exact (b.read_eq _).mpr ⟨p.apply_typed h,
    (c.map (app p.term) (fun r => .app (.refl _) r)).trans (p.runs x).conv⟩

def identity (a : Code) : Program a a where
  term := lam a.ty (var 0)
  typed := .lam a.typed a.input
  run := id
  runs x := (Par.beta (.refl (var 0)) (.refl x.val)).steps

@[simp] theorem run_id (x : a.Elem) : (identity a).run x = x := rfl

theorem under {Γ : Ctx} {t : Tm} (h : HasType Γ t a.ty) :
    HasType Γ (app p.term t) b.ty := by
  have e := (p.typed.inContext Γ).app h
  rwa [b.typed.inst_closed] at e

private def compose (q : Program b c) :=
  lam a.ty (app q.term (app p.term (var 0)))

theorem trans_step (q : Program b c) (t : Tm) :
    Par (app (p.compose q) t) (app q.term (app p.term t)) := by
  let body := app q.term (app p.term (var 0))
  have e : body.inst t = app q.term (app p.term t) := by
    change app (q.term.inst t) (app (p.term.inst t) t) = _
    rw [q.typed.inst_closed,p.typed.inst_closed]
  rw [← e]
  exact .beta (.refl _) (.refl _)

/-- A composition can share the normal forms of both subprograms.
    Keep this work suspended until a symbolic comparison needs it. -/
def combine {t : Tm} {d : Code} (h : Normalizes t) (f : Tm → Tm → Tm)
    (map : ∀ {x y u v}, Par x y → Par u v → Par (f x u) (f y v))
    (q : Program d c) (e : t = f p.term q.term) : Thunk (NormalForm t) :=
  ⟨fun _ =>
    let x := p.form.get
    let y := q.form.get
    have steps : Steps t (f x.val y.val) := by
      rw [e]
      exact (x.property.1.map (fun a => f a _) (fun r => map r (.refl _))).trans
        (y.property.1.map (f x.val) (fun r => map (.refl _) r))
    let z := Field.reduce (f x.val y.val) (h.conv steps.conv)
    ⟨z.val,steps.trans z.property.1,z.property.2⟩⟩

def pairSummary {d : Code} (q : Program a d) :
    { s : Summary // s = summarize (lam a.ty (pair (app p.term (var 0)) (app q.term (var 0)) d.ty)) } :=
  ⟨pairInfo (appInfo p.term (var 0) p.info.val ⟨0,0⟩) (appInfo q.term (var 0) q.info.val ⟨0,0⟩),
    by rw [p.info.property,q.info.property]; rfl⟩

def compact {d : Code} (q : Program c d) : Bool := p.info.val.calls + q.info.val.calls ≤ limit

def trans (q : Program b c) : Program a c where
  term := p.compose q
  info := ⟨appInfo q.term (app p.term (var 0)) q.info.val
    (appInfo p.term (var 0) p.info.val ⟨0,0⟩), by rw [p.info.property,q.info.property]; rfl⟩
  typed := .lam a.typed (q.under (p.under a.input))
  form := p.combine ((HasType.lam a.typed (q.under (p.under a.input))).normalizes .nil)
    (fun f g => lam a.ty (app g (app f (var 0))))
    (fun u v => .lam (.refl _) (.app v (.app u (.refl _)))) q rfl
  run := q.run ∘ p.run
  runs x := (p.trans_step q x.val).steps.trans
    (((p.runs x).map (app q.term) (fun h => .app (.refl _) h)).trans (q.runs _))

@[simp] theorem run_trans (q : Program b c) (x : a.Elem) :
    (p.trans q).run x = q.run (p.run x) := rfl

end Program
end Jihoo.Kan
