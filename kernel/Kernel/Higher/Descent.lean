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
      c.branches (prior ++ cs.take k) c.points c.links v.2 := by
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

private def largest : List Nat → Nat
  | [] => 0
  | x :: xs => max x (largest xs)

private theorem member {α : Type} {x : α} {xs : List α} (f : α → Nat)
    (h : x ∈ xs) : f x ≤ largest (xs.map f) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

/-- Count applications in the boundary program. Let-bound points
may be used more than once. Each application is charged only once. -/
private def nodes : Boundary → Nat
  | .letPoint a b => nodes a + nodes b
  | .node .. => 1
  | _ => 0

private def bound (s : Signature) :=
  largest ((s.constructors.flatMap Constructor.walls).map (fun v => nodes v.2))

private def base (W : World) : Term → Nat
  | .family i _ _ => ((W.signatures[i]?).map bound).getD 0 + 1
  | _ => 1

private theorem positive (W : World) (d : Term) : 0 < base W d := by
  cases d <;> simp [base]

private def fields (W : World) (d : Term) (k : Nat) :=
  ((Term.constructor? W d k).map (fun c => c.fields.length)).getD 0

/- Give a node of tag k weight B^k, with B larger than any single
boundary program. Count only the heaviest chain of recursive children.
This permits arbitrary duplication without charging for ordinary fields.
Structural recursion on the argument list avoids a size assumption. -/
mutual
private def rank (W : World) : Term → Nat
  | .intro d k xs _ => largest ((ranks W xs).drop (fields W d k)) + base W d ^ k
  | _ => 0

private def ranks (W : World) : Term → List Nat
  | .cons _ x xs => rank W x :: ranks W xs
  | _ => []
end

private theorem ranks_items (W : World) (xs : Term) :
    ranks W xs = xs.items.map (rank W) := by
  induction xs using Term.items.induct with
  | case1 _ _ _ ih => rw [ranks,Term.items, List.map_cons, ih]
  | case2 t ne => rw [ranks.eq_2 _ t ne,Term.items.eq_2 t ne]; rfl

private def height (W : World) (xs : List Term) := largest (xs.map (rank W))

private theorem rank_intro {W : World} {d : Term} {k : Nat} {c : Constructor}
    (h : Term.constructor? W d k = some c) (xs : Term) (ds : List Dim) :
    rank W (.intro d k xs ds) = height W (xs.items.drop c.fields.length) + base W d ^ k := by
  simp only [rank, ranks_items, fields, h, Option.map_some, Option.getD_some,
    height, List.map_drop]

private theorem selected (W : World) (xs : List Term) (j : Nat) :
    rank W (xs.getD j .nil) ≤ height W xs := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[j]? with
  | none => exact Nat.zero_le _
  | some t => exact member _ (List.mem_of_getElem? e)

private theorem selection (W : World) (xs : List Term) (js : List Nat) :
    height W (Boundary.select xs js) ≤ height W xs := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih => exact Nat.max_le.mpr ⟨selected W xs j,ih⟩

private theorem listArgs (xs : List Term) : (Term.args xs).items = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (Term.args xs).items = _
    rw [ih]

/-- The maximum possible charge for one earlier constructor. -/
private def earlier (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => b ^ k

private theorem earlier_le {b j k : Nat} (pos : 0 < b) (h : j < k) :
    b ^ j ≤ earlier b k := by
  cases k with
  | zero => contradiction
  | succ k => exact Nat.pow_le_pow_right pos (by omega)

private theorem program {W V : World} {Γ : Ctx} {ps domains : List Term}
    {i k n : Nat} {us : List Level} {p : Term} {s : Signature} {e : Boundary}
    {links : List (Nat × Nat)} (decl : W.signatures[i]? = some s)
    (good : End V Γ ps domains (s.constructors.take k) n links e)
    (xs recs : List Term) (ds : List Dim) :
    rank W (e.value (.family i us p) xs recs ds) ≤
      height W recs + nodes e * earlier (base W (.family i us p)) k := by
  let d := Term.family i us p
  induction good generalizing recs with
  | input _ => exact Nat.le_trans (selected _ _ _) (Nat.le_add_right _ _)
  | link _ _ | branch _ _ => exact Nat.zero_le _
  | @node _ _ j c fs js rs h chk _ _ _ _ =>
    rw [List.getElem?_take] at h
    split at h
    · rename_i lt
      have prev : Term.constructor? W (.family i us p) j = some c := by
        simp [Term.constructor?, decl, h]
      rw [Boundary.value,rank_intro prev,listArgs,← fieldCount chk d xs ds]
      simp only [d,List.drop_left,nodes,Nat.one_mul]
      exact Nat.add_le_add (selection W recs js) (earlier_le (positive _ _) lt)
    · contradiction
  | @letPoint _ _ a b _ _ left right =>
    have la := left recs
    have lb := right (a.value d xs recs ds :: recs)
    change _ ≤ max (rank W (a.value d xs recs ds)) (height W recs) + _ at lb
    rw [Boundary.value,nodes,Nat.add_mul,← Nat.add_assoc]
    exact Nat.le_trans lb (Nat.add_le_add_right
      (Nat.max_le.mpr ⟨la, Nat.le_add_right _ _⟩) _)

private theorem faceLt {W : World} (valid : W.Valid) {i k : Nat} {us : List Level}
    {ps xs : Term} {ds : List Dim} {s : Signature} {c : Constructor} {v : Dim × Boundary}
    (decl : W.signatures[i]? = some s) (look : s.constructors[k]? = some c) (hv : v ∈ c.walls) :
    rank W (c.value (.family i us ps) xs ds v.2) <
      rank W (.intro (.family i us ps) k xs ds) := by
  obtain ⟨_,sig⟩ := checkedSignature valid decl
  have good := checkedFace sig look hv
  rw [List.nil_append] at good
  have ctor : Term.constructor? W (.family i us ps) k = some c := by
    simp [Term.constructor?,decl,look]
  rw [rank_intro ctor]
  refine Nat.lt_of_le_of_lt (program decl good _ _ _) (Nat.add_lt_add_left ?_ _)
  have low : nodes v.2 < base W (.family i us ps) := by
    simp only [base, decl, Option.map_some, Option.getD_some]
    exact Nat.lt_succ_of_le (member (fun v : Dim × Boundary => nodes v.2)
      (List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? look,hv⟩))
  cases k with
  | zero => simp [earlier]
  | succ k =>
    rw [earlier,Nat.pow_succ,Nat.mul_comm (_ ^ k)]
    exact Nat.mul_lt_mul_of_pos_right low (Nat.pow_pos (positive W _))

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
    rank W y < rank W x := by
  cases h with
  | input eq sub =>
    rw [rank_intro eq]
    exact Nat.lt_of_le_of_lt (member _ (List.mem_of_mem_take sub))
      (Nat.lt_add_of_pos_right (Nat.pow_pos (positive _ _)))
  | link eq _ | branch eq _ =>
    rw [rank_intro eq]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_add_of_pos_right (Nat.pow_pos (positive _ _)))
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
    (InvImage.wf (rank W) Nat.lt_wfRel.wf)

end Descent
end Jihoo.Higher
