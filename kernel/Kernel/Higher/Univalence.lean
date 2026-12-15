import Kernel.Higher
import Kernel.Higher.Specialization

/-! An independent statement of univalence in the higher syntax.
Rebuild the theory using only ordinary definitions and check both
the claimed type and the computational action. -/
namespace Jihoo.Higher.Univalence

/-- Under the binders for A and B, the paths in their universe. -/
def paths (u : Level) : Term := .eq (.univ u) (.var 1) (.var 0)

/-- The full equivalence type, for all A and B. -/
def principle (u : Level) : Term :=
  .pi (.univ u) (.pi (.univ u) (.equiv (paths u) (.equiv (.var 1) (.var 0))))

/-- In the context A B p, expose the function underlying the
equivalence assigned to p. -/
def body (t : Term) : Term :=
  .fst (.app (.fst (.app (.app t (.var 2)) (.var 1))) (.var 0))

def action (t : Term) : Term := .lam (.lam (.lam (body t)))

def actionType (u : Level) : Term :=
  .pi (.univ u) (.pi (.univ u) (.pi (paths u) (.pi (.var 2) (.var 2))))

/-- In the same context, λ x → transp (λ i → p i) 0 x. -/
def move : Term :=
  .lam (.coe (.atp (.var 1) (.var 0) (.var 3) (.var 2)) .zero (.var 0))

def transport : Term := .lam (.lam (.lam move))

theorem levels (u : Level) : (principle (Level.param 0)).levels [u] = principle u := by
  change principle ((Level.param 0).inst [u]) = _
  rw [Level.inst_param]

variable {W : World} {k : Nat}

def Exact (W : World) (k : Nat) := (W.defs[k]?).map Defn.type = some (principle (Level.param 0))

theorem specialize (h : Exact W k) (Γ : Ctx) (u : Level) :
    Synth W Γ (.ref k [u]) (principle u) := by
  obtain ⟨d,look,t⟩ := Option.map_eq_some_iff.mp h
  have e : d.type.levels [u] = principle u := by rw [t,levels]
  rw [← e]
  exact .ref look

theorem action_typed (h : Exact W k) (u : Level) :
    Checks W {} (action (.ref k [u])) (actionType u) := by
  let Γ := ((({} : Ctx).bind (.univ u)).bind (.univ u)).bind (paths u)
  have t := specialize h Γ u
  have a : Synth W Γ (.var 2) (.univ u) := .var rfl
  have b : Synth W Γ (.var 1) (.univ u) := .var rfl
  have p : Synth W Γ (.var 0) (.eq (.univ u) (.var 2) (.var 1)) := .var rfl
  have f := Synth.app t .refl (.synth a .refl)
  have e := Synth.app f .refl (.synth b .refl)
  have g := Synth.fst e .refl
  have y := Synth.app g .refl (.synth p .refl)
  exact .lam .refl (.lam .refl (.lam .refl (.synth (.fst y .refl) .refl)))

theorem transport_typed (W : World) (u : Level) :
    Checks W {} transport (actionType u) := by
  let Γ := (((({} : Ctx).bind (.univ u)).bind (.univ u)).bind (paths u)).bind (.var 2)
  have p : Synth W Γ.dim (.var 1) (.eq (.univ u) (.var 3) (.var 2)) := .var rfl
  have x : Synth W Γ (.var 0) (.var 3) := .var rfl
  have d : (Dim.var 0).width ≤ Γ.dim.dims := by change (Dim.var 0).width ≤ 1; decide
  have a : Forms W Γ.dim (.atp (.var 1) (.var 0) (.var 3) (.var 2)) u :=
    .intro (.atp p .refl d) .refl
  have e : Dim.zero.width ≤ Γ.dims := Nat.zero_le _
  have c := Synth.coe a e (by intro f hf; contradiction) (.synth x (.heads .refl .left .refl))
  exact .lam .refl (.lam .refl (.lam .refl (.lam .refl (.synth c (.heads .right .refl .refl)))))

theorem compute (h : Uniform W (body (.ref k [Level.param 0])) move) (u : Level) :
    Conv W (action (.ref k [u])) transport := by
  have e := h [u]
  change Red W (body (.ref k [(Level.param 0).inst [u]])) move at e
  rw [Level.inst_param] at e
  exact .lam (.lam (.lam (.heads e .refl .refl)))

/-- A single definition in a valid world works at every level.
No inductive or higher inductive declarations are needed. -/
structure Witness (W : World) (k : Nat) : Prop where
  valid : W.Valid
  noShapes : W.shapes = #[]
  noFamilies : W.signatures = #[]
  proved : ∀ u, Checks W {} (.ref k [u]) (principle u)
  forward : ∀ u, Checks W {} (action (.ref k [u])) (actionType u)
  expected : ∀ u, Checks W {} transport (actionType u)
  computes : ∀ u, Conv W (action (.ref k [u])) transport

private def verify : List Defn → Theory → Result Theory
  | [],T => .ok T
  | d :: rest,T => do verify rest (← T.define d.type d.value)

def certify (ds : List Defn) (index : Nat) : Result { V // Witness V index } := do
  let T ← verify ds Theory.empty
  let some v := expose T.val ({} : Budget).depth (body (.ref index [Level.param 0]))
    | throw "could not expose the forward map"
  if h : T.val.shapes = #[] ∧ T.val.signatures = #[] ∧
      (T.val.defs[index]?).map Defn.type = some (principle (Level.param 0)) ∧ v.val = move then
    return ⟨T.val, by
      obtain ⟨s,f,p,e⟩ := h
      exact ⟨T.property,s,f,fun u => .synth (specialize p {} u) .refl,
        action_typed p,transport_typed _,compute (e ▸ v.property)⟩⟩
  throw "inexact univalence certificate"

theorem exists_of_ok (ds : List Defn) (index : Nat)
    (h : (certify ds index).isOk) : ∃ V, Witness V index := by
  cases eq : certify ds index with
  | ok w => exact ⟨_,w.property⟩
  | error => rw [eq] at h; contradiction

end Jihoo.Higher.Univalence
