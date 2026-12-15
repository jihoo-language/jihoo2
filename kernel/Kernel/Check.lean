import Kernel.Normalize

namespace Jihoo
open Tm

inductive Failure where
  | unbound (index : Nat)
  | expectedType
  | expectedFunction
  | expectedPair
  | expectedLine
  | mismatch
  deriving DecidableEq, Repr

abbrev Result := Except Failure

def lookup (Γ : Ctx) (k : Nat) : Option { a // Lookup Γ k a } :=
  match Γ, k with
  | [], _ => none
  | a :: _, 0 => some ⟨a.wk, .here⟩
  | _ :: Δ, i+1 => do
    let ⟨a, h⟩ ← lookup Δ i
    return ⟨a.wk, .there h⟩

theorem HasType.typeNormalizes {Γ t a} (h : HasType Γ t a) (wf : WellFormed Γ) :
    Normalizes a := by
  obtain ⟨_, ha⟩ := h.valid wf
  exact ha.normalizes wf

/-- Syntactically identical types need no reduction. Otherwise compare
    the unique normal forms, including annotations and binder bodies. -/
def convertible {a b : Tm} (ha : Normalizes a) (hb : Normalizes b) : Decidable (Conv a b) :=
  if e : a = b then isTrue (e ▸ Conv.refl a)
  else
    let x := normalize a ha
    let y := normalize b hb
    if e : x.val = y.val then
      isTrue ⟨_, x.property.1, e.symm ▸ y.property.1⟩
    else isFalse (fun c => e (normalForm_unique x y c))

abbrev Inferred (Γ : Ctx) (t : Tm) := { a // HasType Γ t a }

def headType {Γ t} (wf : WellFormed Γ) (r : Inferred Γ t) :
    { a // HasType Γ t a ∧ headStep a = none } :=
  match h : headStep r.val with
  | none => ⟨r.val, r.property, h⟩
  | some ⟨next, p⟩ =>
    let v := normalize next ((r.property.typeNormalizes wf).conv p.steps.conv)
    let path := Steps.step p v.property.1
    ⟨v.val, r.property.reduceType wf path, Tm.normal_halt v.property.2⟩

def level {Γ t} (wf : WellFormed Γ) (r : Inferred Γ t) :
    Result { i // HasType Γ t (.univ i) } :=
  match headType wf r with
  | ⟨.univ i, h⟩ => .ok ⟨i, h.1⟩
  | _ => .error .expectedType

private theorem domain {Γ f a b} (wf : WellFormed Γ)
    (hf : HasType Γ f (.pi a b)) : ∃ i, HasType Γ a (.univ i) := by
  obtain ⟨_, hp⟩ := hf.valid wf
  obtain ⟨_, _, ha, _⟩ := hp.pi_inv
  exact ⟨_, ha⟩

private theorem coerce {Γ x a b} (hx : HasType Γ x a) (eq : Conv a b)
    (ty : ∃ i, HasType Γ b (.univ i)) : HasType Γ x b := by
  obtain ⟨_, hb⟩ := ty
  exact hx.conv eq hb

private theorem typedNormalizes {Γ a} (wf : WellFormed Γ)
    (ty : ∃ i, HasType Γ a (.univ i)) : Normalizes a := by
  obtain ⟨_, h⟩ := ty
  exact h.normalizes wf

private theorem extend {Γ x a} (wf : WellFormed Γ) (hx : HasType Γ x a) :
    WellFormed (a :: Γ) := by
  obtain ⟨_, ha⟩ := hx.valid wf
  exact wf.cons ha

/-- Inference consumes only explicit terms. Context evidence and the
    derivation in every successful result are erased by Lean. -/
def infer (Γ : Ctx) (wf : WellFormed Γ) (t : Tm) : Result (Inferred Γ t) :=
  match t with
  | .var i => do
    let some ⟨a, h⟩ := lookup Γ i | throw (.unbound i)
    return ⟨a, .var h⟩
  | .univ i => .ok ⟨.univ (i+1), .univ i⟩
  | .pi a b => do
    let ⟨i, ha⟩ ← level wf (← infer Γ wf a)
    let next := wf.cons ha
    let ⟨j, hb⟩ ← level next (← infer (a :: Γ) next b)
    return ⟨.univ (max i j), .pi ha hb⟩
  | .lam a body => do
    let ⟨_, ha⟩ ← level wf (← infer Γ wf a)
    let ⟨b, ht⟩ ← infer (a :: Γ) (wf.cons ha) body
    return ⟨.pi a b, .lam ha ht⟩
  | .app f x => do
    let ⟨.pi _ b, hf⟩ := headType wf (← infer Γ wf f) | throw .expectedFunction
    let ⟨_, hx⟩ ← infer Γ wf x
    have ha := domain wf hf.1
    let isTrue eq := convertible (hx.typeNormalizes wf) (typedNormalizes wf ha)
      | throw .mismatch
    return ⟨b.inst x, .app hf.1 (coerce hx eq ha)⟩
  | .sigma a b => do
    let ⟨i, ha⟩ ← level wf (← infer Γ wf a)
    let next := wf.cons ha
    let ⟨j, hb⟩ ← level next (← infer (a :: Γ) next b)
    return ⟨.univ (max i j), .sigma ha hb⟩
  | .pair x y b => do
    let ⟨a, hx⟩ ← infer Γ wf x
    let next := extend wf hx
    let ⟨_, hb⟩ ← level next (← infer (a :: Γ) next b)
    let ⟨_, hy⟩ ← infer Γ wf y
    let isTrue eq := convertible (hy.typeNormalizes wf) ((hb.inst hx).normalizes wf)
      | throw .mismatch
    return ⟨.sigma a b, .pair hx hb (hy.conv eq (hb.inst hx))⟩
  | .fst p => do
    let ⟨.sigma a _, hp⟩ := headType wf (← infer Γ wf p) | throw .expectedPair
    return ⟨a, .fst hp.1⟩
  | .snd p => do
    let ⟨.sigma _ b, hp⟩ := headType wf (← infer Γ wf p) | throw .expectedPair
    return ⟨b.inst (.fst p), .snd hp.1⟩
  | .line a => do
    let next := wf.dsub Dim.shift
    let ⟨i, ha⟩ ← level next (← infer (Γ.map dwk) next a)
    return ⟨.univ i, .line ha⟩
  | .dlam body => do
    let ⟨a, ht⟩ ← infer (Γ.map dwk) (wf.dsub Dim.shift) body
    return ⟨.line a, .dlam ht⟩
  | .dapp p r => do
    let ⟨.line a, hp⟩ := headType wf (← infer Γ wf p) | throw .expectedLine
    return ⟨a.dinst r, .dapp hp.1⟩

def inferLevel {Γ : Ctx} (wf : WellFormed Γ) (t : Tm) :
    Result { i // HasType Γ t (.univ i) } := do
  level wf (← infer Γ wf t)

/-- Verify the goal independently of the candidate. The caller must
    supply evidence for any assumptions already in the context. -/
def checkIn {Γ : Ctx} (wf : WellFormed Γ) (goal candidate : Tm) :
    Result { i // HasType Γ goal (.univ i) ∧ HasType Γ candidate goal } := do
  let ⟨i, hg⟩ ← inferLevel wf goal
  let ⟨_, ht⟩ ← infer Γ wf candidate
  let isTrue eq := convertible (ht.typeNormalizes wf) (hg.normalizes wf)
    | throw .mismatch
  return ⟨i, hg, ht.conv eq hg⟩

def check := checkIn .nil

theorem check_sound {goal candidate} (h : (check goal candidate).isOk) :
    (∃ i, HasType [] goal (.univ i)) ∧ HasType [] candidate goal := by
  cases e : check goal candidate with
  | ok r => exact ⟨⟨_, r.property.1⟩, r.property.2⟩
  | error _ => rw [e] at h; contradiction

end Jihoo
