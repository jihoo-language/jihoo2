import Kernel.Kan.Program

/-! A symbolic argument contains a single ordinary variable. It may
    expose projections, provided substitution of a normal value
    reconstructs that value by conversion. -/
namespace Jihoo.Kan
open Tm

structure Probe (a : Code) where
  expand : Tm → Tm
  typed : ∀ {Γ t}, HasType Γ t a.ty → HasType Γ (expand t) a.ty
  inst : ∀ t u, (expand t).inst u = expand (t.inst u)
  covers : ∀ {t} (x : a.Elem), Conv t x.val → Conv (expand t) x.val

namespace Probe
variable {a b : Code}

def input (a : Code) : Probe a where
  expand := id
  typed h := h
  inst _ _ := rfl
  covers _ h := h

/-- A program already known to act as the identity can reveal the
    introduction form of a symbolic input. -/
def ofIdentity (p : Program a a) (id : ∀ x, p.run x = x) : Probe a where
  expand := app p.term
  typed h := p.under h
  inst t u := by
    change app (p.term.inst u) (t.inst u) = _
    rw [p.typed.inst_closed]
  covers x h := by
    have r := p.runs x
    rw [id] at r
    exact (h.map (app p.term) fun s => .app (.refl _) s).trans r.conv

variable (s : Probe a)

def term := s.expand (var 0)

theorem type : HasType [a.ty] s.term a.ty := s.typed a.input

theorem represents (x : a.Elem) : Conv (s.term.inst x.val) x.val := by
  rw [term,s.inst]
  exact s.covers x (.refl _)

def Same (f g : Tm) := Conv (app f s.term) (app g s.term)

def result (p : Program a b) : NormalForm (app p.term s.term) :=
  let wf := WellFormed.cons .nil a.typed
  have steps := p.form.get.property.1.map (app · s.term) (fun z => .app z (.refl _))
  let v := Field.reduce _ (((p.under s.type).normalizes wf).conv steps.conv)
  ⟨v.val,steps.trans v.property.1,v.property.2⟩

def compare (p q : Program a b) : Decidable (s.Same p.term q.term) :=
  match p.sameTerm q with
  | .isTrue h => .isTrue (by rw [h]; exact .refl _)
  | .isFalse _ =>
    let x := s.result p
    let y := s.result q
    if e : x.val = y.val then .isTrue ⟨_,x.property.1,e.symm ▸ y.property.1⟩
    else .isFalse fun h => e (normalForm_unique x y h)

private theorem apply (p : Program a b) (x : a.Elem) :
    Conv ((app p.term s.term).inst x.val) (p.run x).val := by
  change Conv (app (p.term.inst x.val) (s.term.inst x.val)) _
  rw [p.typed.inst_closed]
  exact ((s.represents x).map (app p.term) (fun z => .app (.refl _) z)).trans (p.runs x).conv

theorem same_at (p q : Program a b) (x : a.Elem)
    (h : Conv ((app p.term s.term).inst x.val) ((app q.term s.term).inst x.val)) :
    p.run x = q.run x := by
  have c := (s.apply p x).symm.trans (h.trans (s.apply q x))
  exact Subtype.ext (c.normal (p.run x).property.2 (q.run x).property.2)

theorem same_action (p q : Program a b) (h : s.Same p.term q.term) (x : a.Elem) :
    p.run x = q.run x :=
  s.same_at p q x (h.inst (.refl x.val))

def RoundTrip (f g : Tm) := Conv (app g (app f s.term)) s.term

def test (p : Program a b) (q : Program b a) : Decidable (s.RoundTrip p.term q.term) :=
  let wf := WellFormed.cons .nil a.typed
  convertible ((q.under (p.under s.type)).normalizes wf) (s.type.normalizes wf)

theorem restores_at (p : Program a b) (q : Program b a) (x : a.Elem)
    (c : Conv ((app q.term (app p.term s.term)).inst x.val) (s.term.inst x.val)) :
    q.run (p.run x) = x := by
  change Conv (app (q.term.inst x.val) ((app p.term s.term).inst x.val)) _ at c
  rw [q.typed.inst_closed] at c
  have step := ((s.apply p x).map (app q.term) (fun z => .app (.refl _) z)).trans (q.runs _).conv
  exact Subtype.ext ((step.symm.trans (c.trans (s.represents x))).normal
    (q.run _).property.2 x.property.2)

theorem restores (p : Program a b) (q : Program b a)
    (h : s.RoundTrip p.term q.term) (x : a.Elem) : q.run (p.run x) = x :=
  s.restores_at p q x (h.inst (.refl x.val))

end Probe
end Jihoo.Kan
