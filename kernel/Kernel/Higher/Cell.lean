import Kernel.Face

/-! A cell has an ordered list of pairs of opposite faces. Each face
names an earlier constructor applied to interval expressions. These
can use connections and reversals, so reducing one face can expose
another. -/
namespace Jihoo.Higher

/-- Arguments are in application order. The last coordinate in a
clause has de Bruijn index zero. -/
structure Point where
  tag : Nat
  args : List Dim
  deriving DecidableEq, Repr

namespace Point

def subst (σ : Nat → Dim) (p : Point) : Point := ⟨p.tag, p.args.map (Dim.subst σ)⟩

def env (p : Point) (i : Nat) := p.args.reverse.getD i Dim.zero

@[simp] theorem subst_subst (p : Point) (σ τ : Nat → Dim) :
    (p.subst σ).subst τ = p.subst (Dim.subst τ ∘ σ) := by
  simp [subst, List.map_map, Function.comp_def, Dim.subst_subst]

@[simp] theorem env_subst (p : Point) (σ : Nat → Dim) :
    (p.subst σ).env = Dim.subst σ ∘ p.env := by
  funext i
  simp only [subst, env, ← List.map_reverse, List.getD, List.getElem?_map, Function.comp_apply]
  cases p.args.reverse[i]? <;> simp [Dim.zero]

end Point

structure Cell where
  boundary : List (Point × Point)
  deriving DecidableEq, Repr

namespace Cell
def arity (c : Cell) := c.boundary.length

def walls (c : Cell) : List (Dim × Point) :=
  c.boundary.zipIdx.flatMap fun (ends, i) =>
    let r := Dim.var (c.arity - 1 - i)
    [(r.rev, ends.1), (r, ends.2)]

def generic (c : Cell) (tag : Nat) : Point :=
  ⟨tag, ((List.range c.arity).map Dim.var).reverse⟩
end Cell

abbrev Shape := List Cell

namespace Shape
variable {S : Shape} {p q r s : Point}

/-- A step selects any applicable face, without a priority order. -/
inductive Step (S : Shape) (p : Point) : Point → Prop where
  | face {c : Cell} {w : Dim × Point} : S[p.tag]? = some c → w ∈ c.walls →
      w.1.subst p.env = Dim.one → Step S p (w.2.subst p.env)

inductive Steps (S : Shape) : Point → Point → Prop where
  | refl {p : Point} : Steps S p p
  | cons {p q r : Point} : Step S p q → Steps S q r → Steps S p r

def Join (S : Shape) (p q : Point) := ∃ r, Steps S p r ∧ Steps S q r

theorem Step.subst (h : Step S p q) (σ : Nat → Dim) : Step S (p.subst σ) (q.subst σ) := by
  cases h with
  | @face c w hc hw e =>
    rw [Point.subst_subst, ← Point.env_subst]
    exact .face hc hw (by rw [Point.env_subst, ← Dim.subst_subst, e, Dim.subst_endpoint])

theorem Steps.subst (h : Steps S p q) (σ : Nat → Dim) : Steps S (p.subst σ) (q.subst σ) := by
  induction h with
  | refl => exact .refl
  | cons a _ ih => exact .cons (a.subst σ) ih

theorem Steps.trans (h : Steps S p q) (k : Steps S q r) : Steps S p r := by
  induction h with
  | refl => exact k
  | cons a _ ih => exact .cons a (ih k)

theorem Join.subst (h : Join S p q) (σ : Nat → Dim) : Join S (p.subst σ) (q.subst σ) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a.subst σ, b.subst σ⟩

def next? (S : Shape) (p : Point) : Option Point := do
  let c ← S[p.tag]?
  let w ← c.walls.find? fun w => decide (w.1.subst p.env = Dim.one)
  return w.2.subst p.env

theorem next_step (h : next? S p = some q) : Step S p q := by
  simp only [next?, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨_, hc, _, hw, rfl⟩ := h
  have ok := List.find?_some hw
  exact .face hc (List.mem_of_find?_eq_some hw) (of_decide_eq_true ok)

theorem Step.moves (h : Step S p q) : next? S p ≠ none := by
  cases h with
  | @face c w hc hw e =>
    simp only [next?, hc, Option.bind_eq_bind, Option.bind_some]
    cases hx : c.walls.find? (fun w => decide (w.1.subst p.env = Dim.one)) with
    | none => exact False.elim ((List.find?_eq_none.mp hx w hw) (decide_eq_true e))
    | some => simp

def follow (S : Shape) : Nat → Point → Point
  | 0, p => p
  | n+1, p => match next? S p with
    | none => p
    | some q => follow S n q

def reduce (S : Shape) (p : Point) := follow S p.tag p

theorem follows (n : Nat) (p : Point) : Steps S p (follow S n p) := by
  induction n generalizing p with
  | zero => exact .refl
  | succ _ ih =>
    rw [follow]
    split
    · exact .refl
    · exact .cons (next_step (by assumption)) (ih _)

theorem reduces (S : Shape) (p : Point) : Steps S p (reduce S p) := follows _ _

def Fits (S : Shape) (n : Nat) (p : Point) :=
  S[p.tag]?.map Cell.arity = some p.args.length ∧ ∀ d ∈ p.args, d.width ≤ n

instance (S : Shape) (n : Nat) (p : Point) : Decidable (Fits S n p) := by
  unfold Fits; infer_instance

/-- Check intersections while leaving all other dimensions free. -/
def Compatible (S : Shape) (w v : Dim × Point) :=
  ∀ f ∈ (w.1.meet v.1).faces,
    reduce S (w.2.subst (Face.subst f)) = reduce S (v.2.subst (Face.subst f))

instance (S : Shape) (w v : Dim × Point) : Decidable (Compatible S w v) := by
  unfold Compatible; infer_instance

def Valid (S : Shape) :=
  ∀ ic ∈ S.zipIdx, ∀ w ∈ ic.1.walls,
    w.2.tag < ic.2 ∧ Fits S ic.1.arity w.2 ∧ ∀ v ∈ ic.1.walls, Compatible S w v

instance (S : Shape) : Decidable (Valid S) := by unfold Valid; infer_instance

theorem Valid.wall (h : Valid S) {i : Nat} {c : Cell} (hc : S[i]? = some c)
    {w : Dim × Point} (hw : w ∈ c.walls) :
    w.2.tag < i ∧ Fits S c.arity w.2 ∧ ∀ v ∈ c.walls, Compatible S w v :=
  h (c,i) (by simpa [List.mem_zipIdx_iff_getElem?] using hc) w hw

theorem Step.lt (h : Step S p q) (valid : Valid S) : q.tag < p.tag := by
  cases h with
  | face hc hw _ => exact (valid.wall hc hw).1

theorem Step.join (a : Step S p q) (b : Step S p r) (valid : Valid S) : Join S q r := by
  cases a with
  | @face c w hc hw ew =>
    cases b with
    | @face d v hd hv ev =>
      cases Option.some.inj (hd.symm.trans hc)
      have both : (w.1.meet v.1).subst p.env = Dim.one := by simp [ew, ev]
      obtain ⟨f,hf,fac⟩ := Dim.covers both
      have eq := (valid.wall hc hw).2.2 v hv f hf
      have j : Join S (w.2.subst (Face.subst f)) (v.2.subst (Face.subst f)) :=
        ⟨_, reduces _ _, by rw [eq]; exact reduces _ _⟩
      simpa only [Point.subst_subst, fac] using j.subst p.env

theorem Steps.tag_le (h : Steps S p q) (valid : Valid S) : q.tag ≤ p.tag := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_of_lt (a.lt valid))

/-- Local overlap checks imply global confluence, including after
specializing one cell at arbitrary compound coordinates. -/
theorem confluent (valid : Valid S) (a : Steps S p q) (b : Steps S p r) : Join S q r := by
  induction n : p.tag using Nat.strongRecOn generalizing p q r with
  | ind n ih =>
    cases a with
    | refl => exact ⟨_, b, .refl⟩
    | @cons _ x _ px xq =>
      cases b with
      | refl => exact ⟨_, .refl, .cons px xq⟩
      | @cons _ y _ py yr =>
        obtain ⟨t,xt,yt⟩ := px.join py valid
        subst n
        obtain ⟨u,qu,tu⟩ := ih _ (px.lt valid) xq xt rfl
        obtain ⟨v,rv,tv⟩ := ih _ (py.lt valid) yr yt rfl
        obtain ⟨z,uz,vz⟩ := ih _ (Nat.lt_of_le_of_lt (xt.tag_le valid) (px.lt valid)) tu tv rfl
        exact ⟨z, qu.trans uz, rv.trans vz⟩

theorem done (valid : Valid S) (n : Nat) (cap : p.tag ≤ n) : next? S (follow S n p) = none := by
  induction n generalizing p with
  | zero =>
    cases h : next? S p with
    | some q => have := (next_step h).lt valid; omega
    | none => exact h
  | succ _ ih =>
    rw [follow]
    split
    · assumption
    · rename_i q h
      have := (next_step h).lt valid
      exact ih (by omega)

theorem normal (valid : Valid S) (p : Point) : next? S (reduce S p) = none :=
  done valid _ (Nat.le_refl _)

theorem Steps.stuck (h : Steps S p q) (e : next? S p = none) : p = q := by
  cases h with
  | refl => rfl
  | cons a _ => exact False.elim (a.moves e)

theorem Steps.reduce_eq (h : Steps S p q) (valid : Valid S) : reduce S p = reduce S q := by
  obtain ⟨_,a,b⟩ := confluent valid (reduces S p) (h.trans (reduces S q))
  exact (a.stuck (normal valid p)).trans (b.stuck (normal valid q)).symm

theorem reduce_subst (valid : Valid S) (p : Point) (σ : Nat → Dim) :
    reduce S ((reduce S p).subst σ) = reduce S (p.subst σ) :=
  (((reduces S p).subst σ).reduce_eq valid).symm

theorem join_iff (valid : Valid S) : Join S p q ↔ reduce S p = reduce S q := by
  constructor
  · rintro ⟨_, a, b⟩
    exact (a.reduce_eq valid).trans (b.reduce_eq valid).symm
  · intro h
    exact ⟨_, reduces S p, by rw [h]; exact reduces S q⟩

end Shape
end Jihoo.Higher
