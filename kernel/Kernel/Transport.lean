import Kernel.Path

/-! Transport would turn an element at one coordinate of an arbitrary
    type line into an element at another. Classify exactly when the
    current rules admit such a term. -/
namespace Jihoo
open Tm

def transportType (i : Nat) (r s : Dim) :=
  pi (line (univ i)) (pi (dapp (var 0) r) (dapp (var 1) s))

def stay (i : Nat) (r : Dim) :=
  lam (line (univ i)) (lam (dapp (var 0) r) (var 0))

private abbrev inputs (i : Nat) (r : Dim) : Ctx := [dapp (var 0) r, line (univ i)]

variable {i : Nat} {r : Dim} {t a : Tm}

private theorem fiber (i : Nat) (r : Dim) :
    HasType [line (univ i)] (dapp (var 0) r) (univ i) :=
  .dapp (a := univ i) (.var (.here (a := line (univ i))))

theorem transportType_typed (i : Nat) (r s : Dim) :
    HasType [] (transportType i r s) (univ (i+1)) := by
  have h : HasType [] (transportType i r s) (univ (max (i+1) (max i i))) :=
    .pi (i := i+1) (j := max i i) (.line (.univ i))
      (.pi (i := i) (j := i) (fiber i r) (fiber i s).weaken)
  simpa [Nat.max_eq_left (Nat.le_succ i)] using h

theorem stay_typed (i : Nat) (r : Dim) : HasType [] (stay i r) (transportType i r r) :=
  .lam (.line (.univ i)) (.lam (fiber i r) (.var (.here (a := dapp (var 0) r))))

-- Besides the introduction forms, the only possible weak heads are
-- x : F r, F : line Uᵢ, and F u : Uᵢ for a coordinate u.
private inductive Shape (i : Nat) (r : Dim) (t : Tm) (a : Tm) : Prop where
  | element : Conv (dapp (var 1) r) a → Shape i r t a
  | family : Conv (line (univ i)) a → Shape i r t a
  | type {j} : Conv (univ j) a → Shape i r t a
  | fn {b c} : t.head = .lam → Conv (pi b c) a → Shape i r t a
  | pair {b c} : t.head = .pair → Conv (sigma b c) a → Shape i r t a
  | path {b} : t.head = .dlam → Conv (line b) a → Shape i r t a

private theorem shape (h : HasType (inputs i r) t a) (done : headStep t = none) :
    Shape i r t a := by
  induction t generalizing a with
  | var k =>
    obtain ⟨_, l, c⟩ := premises h
    simp only [Premises, inputs] at l
    cases l with
    | here => exact .element c
    | there l =>
      cases l with
      | here => exact .family c
      | there l => cases l
  | univ =>
    obtain ⟨_, rfl, c⟩ := premises h
    exact .type c
  | pi | sigma =>
    obtain ⟨_, ⟨_, _, _, _, rfl⟩, c⟩ := premises h
    exact .type c
  | lam =>
    obtain ⟨_, ⟨_, _, _, _, rfl⟩, c⟩ := premises h
    exact .fn rfl c
  | pair =>
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, c⟩ := premises h
    exact .pair rfl c
  | line =>
    obtain ⟨_, ⟨_, _, rfl⟩, c⟩ := premises h
    exact .type c
  | dlam =>
    obtain ⟨_, ⟨_, _, rfl⟩, c⟩ := premises h
    exact .path rfl c
  | app _ _ ih _ =>
    obtain ⟨_, ⟨_, _, hf, _, _⟩, _⟩ := premises h
    obtain ⟨d, n⟩ := app_halt.mp done
    cases ih hf d with
    | fn e _ => exact (n e).elim
    | _ => rename_i c; cases c.head rfl rfl
  | fst p ih | snd p ih =>
    obtain ⟨_, ⟨_, _, hp, _⟩, _⟩ := premises h
    obtain ⟨d, n⟩ : headStep p = none ∧ p.head ≠ .pair := by
      first | exact fst_halt.mp done | exact snd_halt.mp done
    cases ih hp d with
    | pair e _ => exact (n e).elim
    | _ => rename_i c; cases c.head rfl rfl
  | dapp p u ih =>
    obtain ⟨_, ⟨_, hp, rfl⟩, c⟩ := premises h
    obtain ⟨d, n⟩ := dapp_halt.mp done
    cases ih hp d with
    | path e _ => exact (n e).elim
    | family e => exact .type (j := i) ((e.line_inv.dinst u).trans c)
    | _ => rename_i e; cases e.head rfl rfl

theorem transport_iff (i : Nat) (r s : Dim) :
    (∃ t, HasType [] t (transportType i r s)) ↔ r = s := by
  constructor
  · rintro ⟨f, hf⟩
    have wf : WellFormed (inputs i r) := .cons (.cons .nil (.line (.univ i))) (fiber i r)
    have first : HasType (inputs i r) (app f.wk.wk (var 1))
        (pi (dapp (var 1) r) (dapp (var 2) s)) :=
      .app (a := line (univ i)) (b := pi (dapp (var 0) r) (dapp (var 1) s))
        hf.weaken.weaken (.var (.there (.here (a := line (univ i)))))
    have term : HasType (inputs i r) (app (app f.wk.wk (var 1)) (var 0)) (dapp (var 1) s) :=
      .app (a := dapp (var 1) r) (b := dapp (var 2) s)
        first (.var (.here (a := dapp (var 0) r)))
    obtain ⟨u, p, done⟩ := term.normalizes wf
    cases shape (term.preserveSteps wf p) (normal_halt done) with
    | element c => exact (Tm.dapp.inj (c.normal rfl rfl)).2
    | _ => rename_i c; cases c.head rfl rfl
  · rintro rfl
    exact ⟨_, stay_typed i r⟩

theorem reject_transport (i : Nat) (t : Tm) :
    (check (transportType i Dim.zero Dim.one) t).isOk = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  cases (transport_iff i Dim.zero Dim.one).mp ⟨_, (check_sound ok).2⟩

/-- A strict lift is a section in the context of an arbitrary input x
    at zero. Its body must specialize to x by conversion. -/
def StrictLift (Γ : Ctx) (a t : Tm) :=
  HasType ((a.dinst Dim.zero).dwk :: Γ.map dwk) t a.wk ∧ Conv (t.dinst Dim.zero) (var 0)

variable {Γ : Ctx}

theorem StrictLift.function (h : StrictLift Γ a t) (ha : HasType (Γ.map dwk) a (univ i)) :
    HasType Γ (lam (a.dinst Dim.zero) (dlam t)) (pi (a.dinst Dim.zero) (line a.wk)) :=
  .lam (ha.dinst _) (.dlam h.1)

/-- Dimension substitution never changes the shape of a normal form.
    A normal body specializing to x must already be x everywhere. -/
theorem StrictLift.constant (h : StrictLift Γ a t) (wf : WellFormed Γ)
    (ha : HasType (Γ.map dwk) a (univ i)) : Conv a (a.dinst Dim.zero).dwk := by
  have ctx := (wf.cons (ha.dinst Dim.zero)).dsub Dim.shift
  let v := normalize t (h.1.normalizes ctx)
  have e : v.val.dinst Dim.zero = var 0 :=
    ((v.property.1.conv.dinst Dim.zero).symm.trans h.2).normal
      (by rw [dinst, normal_dsub]; exact v.property.2) rfl
  have eq : v.val = var 0 := by
    generalize v.val = u at e ⊢
    cases u <;> cases e
    rfl
  have body := h.1.preserveSteps ctx v.property.1
  rw [eq] at body
  have c := body.unique (.var (.here (a := (a.dinst Dim.zero).dwk)))
  simpa only [inst_wk] using c.inst (.refl (var 0))

theorem liftOfConstant (ha : HasType (Γ.map dwk) a (univ i))
    (c : Conv a (a.dinst Dim.zero).dwk) : StrictLift Γ a (var 0) := by
  have hx : HasType ((a.dinst Dim.zero).dwk :: Γ.map dwk)
      (var 0) (a.dinst Dim.zero).dwk.wk := .var .here
  exact ⟨hx.conv (c.symm.map wk (fun p => p.rename _)) ha.weaken, .refl _⟩

theorem strictLift_iff (wf : WellFormed Γ) (ha : HasType (Γ.map dwk) a (univ i)) :
    (∃ t, StrictLift Γ a t) ↔ Conv a (a.dinst Dim.zero).dwk :=
  ⟨fun ⟨_, h⟩ => h.constant wf ha, fun c => ⟨_, liftOfConstant ha c⟩⟩

def CanLift (Γ : Ctx) (a : Tm) :=
  (∃ j, HasType (Γ.map dwk) a (univ j)) ∧ ∃ t, StrictLift Γ a t

theorem CanLift.path {x : Tm} (h : CanLift Γ a) (wf : WellFormed Γ)
    (hx : HasType Γ x (a.dinst Dim.zero)) : HasPath Γ a x x x.constant := by
  obtain ⟨⟨_, ha⟩, ⟨_, lift⟩⟩ := h
  have c := (lift.constant wf ha).symm
  have p := HasPath.refl hx
  have right := c.dinst Dim.one
  rw [dinst_dwk] at right
  exact ⟨p.line.conv c.line (.line ha), ⟨hx, p.left.2⟩,
    ⟨hx.conv right (ha.dinst _), p.right.2⟩⟩

/-- Decide whether a family has a strict lift for every input. The
    test compares the whole family with its constant left endpoint. -/
def checkLiftIn (wf : WellFormed Γ) (a : Tm) :
    Verdict Failure (CanLift Γ a) :=
  match e : inferLevel (wf.dsub Dim.shift) a with
  | .error why => .error why (by
      rintro ⟨⟨_, h⟩, _⟩
      have ok := inferLevel_complete (wf.dsub Dim.shift) h
      rw [e] at ok; contradiction)
  | .ok ⟨i, h⟩ =>
    let v := normalize a (h.normalizes (wf.dsub Dim.shift))
    let left := v.dsub (Dim.single Dim.zero)
    let fixed := left.dsub Dim.shift
    if eq : v.val = fixed.val then
      .ok ⟨⟨i, h⟩, (strictLift_iff wf h).mpr
        (v.property.1.conv.trans (eq.symm ▸ fixed.property.1.conv.symm))⟩
    else .error .mismatch (fun ok => eq (normalForm_unique v fixed ((strictLift_iff wf h).mp ok.2)))

def checkLift := checkLiftIn .nil

theorem checkLift_iff (a : Tm) : (checkLift a).isOk ↔ CanLift [] a :=
  Verdict.correct _

end Jihoo
