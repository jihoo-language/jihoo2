import Kernel.Higher.Rules

/-! Structural termination for the boundary and recursive-input
steps of parameterized inductive types. A face may duplicate a
recursive argument. Total syntax size need not decrease. -/
namespace Jihoo.Higher

private theorem checkedSignature {W : World} (h : W.Valid) {i : Nat} {s : Signature}
    (look : W.signatures[i]? = some s) :
    ∃ V, Constructors V (({} : Ctx).bindAll s.params) [] s.constructors s.level := by
  induction h with
  | empty => simp at look
  | shape _ _ ih | define _ _ _ ih => exact ih look
  | signature _ _ cs _ ih =>
    obtain ⟨hi,e⟩ := Array.getElem?_eq_some_iff.mp look
    simp only [World.extend, Array.getElem_push] at e
    split at e
    · rename_i ok
      exact ih (Array.getElem?_eq_some_iff.mpr ⟨ok,e⟩)
    · subst s
      exact ⟨_,cs⟩

private theorem checkedFace {W : World} {Γ : Ctx} {prior cs : List Constructor} {l : Level}
    (h : Constructors W Γ prior cs l) {k : Nat} {c : Constructor} {v : Dim × Boundary}
    (look : cs[k]? = some c) (hv : v ∈ c.walls) :
    End W ((Γ.bindAll c.fields).extend c.arity) (Term.vars Γ.vars.length c.fields.length)
      c.points c.links c.branches (prior ++ cs.take k) v.2 := by
  induction h generalizing k with
  | nil => simp at look
  | @cons d before tail _ _ _ _ _ _ ends _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero] at look
      cases Option.some.inj look
      obtain ⟨⟨⟨a,b⟩,i⟩,mem,side⟩ := List.mem_flatMap.mp hv
      obtain ⟨lo,hi⟩ := ends (a,b) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at side
      rcases side with rfl | rfl
      · simpa using lo
      · simpa using hi
    | succ k =>
      simpa [List.take_succ_cons] using ih (k := k) look

private theorem fieldCount {W : World} {Γ : Ctx} {vs as : List Term} {fs : Term}
    (h : Arguments W Γ vs as fs) (d : Term) (xs : List Term) (ds : List Dim) :
    (Boundary.payload d xs ds fs).length = as.length := by
  induction as generalizing vs fs with
  | nil => cases h; rfl
  | cons a as ih =>
    cases h with
    | @cons _ _ _ _ x ts _ rest =>
      change (Term.items (Term.cons _ _ (ts.specialize d.universes (d.params ++ xs) ds))).length = _
      rw [Term.items, List.length_cons, List.length_cons]
      exact congrArg Nat.succ (ih rest)

namespace Descent

private noncomputable def weight : Term → Nat
  | .intro d k xs rs => sizeOf (Term.intro d k xs rs)
  | _ => 0

private noncomputable def largest : List Term → Nat
  | [] => 0
  | x :: xs => max (weight x) (largest xs)

private theorem member {x : Term} {xs : List Term} (h : x ∈ xs) : weight x ≤ largest xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

private theorem small {t : Term} {n : Nat} (h : ∀ x ∈ t.items, sizeOf x < n)
    (xs : List Term) (sub : ∀ x ∈ xs, x ∈ t.items) (pos : 0 < n) : largest xs < n := by
  induction xs with
  | nil => exact pos
  | cons x xs ih =>
    have xle : weight x ≤ sizeOf x := by cases x <;> simp [weight]
    have y := Nat.lt_of_le_of_lt xle (h _ (sub x (by simp)))
    have z := ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
    exact Nat.max_lt.mpr ⟨y,z⟩

private theorem itemSmaller (t : Term) : ∀ x ∈ t.items, sizeOf x < sizeOf t := by
  induction t using Term.items.induct with
  | case1 _ a ts ih =>
    intro x mem
    rw [Term.items] at mem
    rw [Term.cons.sizeOf_spec]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih x h
      omega
  | case2 t ne => rw [Term.items.eq_2 t ne]; simp

private theorem selected (xs : List Term) (j : Nat) :
    weight (xs.getD j .nil) ≤ largest xs := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[j]? with
  | none => exact Nat.zero_le _
  | some t => exact member (List.mem_of_getElem? e)

private theorem selection (xs : List Term) (js : List Nat) :
    largest (Boundary.select xs js) ≤ largest xs := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih => exact Nat.max_le.mpr ⟨selected xs j,ih⟩

private theorem listArgs (xs : List Term) : (Term.args xs).items = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (Term.args xs).items = _
    rw [ih]

private abbrev Lt := Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)

private noncomputable def rank (W : World) : Term → Nat × Nat
  | .intro d k xs _ =>
    let n := ((Term.constructor? W d k).map (fun c => c.fields.length)).getD 0
    (largest (xs.items.drop n),k+1)
  | _ => (0,0)

private theorem under {W : World} {y : Term} {n k : Nat} (h : weight y ≤ n) :
    Lt (rank W y) (n,k+1) := by
  unfold rank
  split
  · rename_i d j xs rs
    change sizeOf (Term.intro d j xs rs) ≤ n at h
    rw [Term.intro.sizeOf_spec] at h
    apply Prod.Lex.left
    exact small (t := xs) (n := n) (fun x hx => Nat.lt_trans (itemSmaller xs x hx) (by omega))
      _ (fun x hx => List.mem_of_mem_drop hx) (by omega)
  ·
    cases n with
    | zero => exact Prod.Lex.right _ (Nat.zero_lt_succ _)
    | succ _ => exact Prod.Lex.left _ _ (Nat.zero_lt_succ _)

private theorem faceLt {W : World} (valid : W.Valid) {i k : Nat} {us : List Level}
    {ps xs : Term} {ds : List Dim} {s : Signature} {c : Constructor} {v : Dim × Boundary}
    (decl : W.signatures[i]? = some s) (look : s.constructors[k]? = some c) (hv : v ∈ c.walls) :
    Lt (rank W (c.value (.family i us ps) xs ds v.2))
      (rank W (.intro (.family i us ps) k xs ds)) := by
  obtain ⟨_,sig⟩ := checkedSignature valid decl
  have good := checkedFace sig look hv
  rw [List.nil_append] at good
  have ctor : Term.constructor? W (.family i us ps) k = some c := by
    simp [Term.constructor?, decl,look]
  rw [rank.eq_1,ctor]
  simp only [Option.map_some,Option.getD_some]
  generalize v.2 = edge at good ⊢
  cases good with
  | input _ => exact under (selected _ _)
  | link _ _ | branch _ _ => exact under (Nat.zero_le _)
  | @node j a fs js rs h fields _ _ _ _ =>
    rw [List.getElem?_take] at h
    split at h
    · rename_i lt
      have prev : Term.constructor? W (.family i us ps) j = some a := by
        simp [Term.constructor?, decl,h]
      simp only [Constructor.value,Boundary.value,rank,prev,Option.map_some,Option.getD_some,
        listArgs,← fieldCount fields (Term.family i us ps) (xs.items.take c.fields.length) ds,
        List.drop_left]
      rcases Nat.lt_or_eq_of_le (selection (xs.items.drop c.fields.length) js) with he | he
      · exact Prod.Lex.left _ _ he
      · rw [he]
        exact Prod.Lex.right _ (Nat.succ_lt_succ lt)
    · contradiction

/-- A step follows either a selected boundary or an input on which
an inductive method obtains a recursive result. -/
inductive Step (W : World) : Term → Term → Prop where
  | boundary {d k xs rs y} : Term.boundary? W d k xs rs = some y → Step W y (.intro d k xs rs)
  | input {d k c} {xs : Term} {rs y} : Term.constructor? W d k = some c →
      y ∈ (xs.items.drop c.fields.length).take c.points → Step W y (.intro d k xs rs)
  | link {d k c} {xs : Term} {rs j a b} : Term.constructor? W d k = some c →
      c.links[j]? = some (a,b) →
      Step W (c.linkAt xs j a b) (.intro d k xs rs)
  | branch {d k c} {xs : Term} {rs j} : Term.constructor? W d k = some c →
      j < c.branches.length → Step W (c.branchAt xs j) (.intro d k xs rs)

private theorem decreases {W : World} (valid : W.Valid) {x y : Term} (h : Step W y x) :
    Lt (rank W y) (rank W x) := by
  cases h with
  | input eq sub =>
    rw [rank.eq_1,eq]
    exact under (member (List.mem_of_mem_take sub))
  | link _ _ | branch _ _ =>
    rw [rank.eq_1]
    exact under (Nat.zero_le _)
  | @boundary d k xs ds y eq =>
    cases d <;> try contradiction
    simp only [Term.boundary?,Term.constructor?,Constructor.atFace?,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at eq
    obtain ⟨_,⟨_,decl,look⟩,v,hv,rfl⟩ := eq
    exact faceLt (v := v) valid decl look (List.mem_of_find?_eq_some hv)

/-- Well-foundedness holds for every registered signature, with no
restrictions on the dimensions applied to the constructor. -/
theorem wellFounded {W : World} (valid : W.Valid) : WellFounded (Step W) :=
  Subrelation.wf (fun h => decreases valid h)
    (InvImage.wf (rank W) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

end Descent
end Jihoo.Higher
