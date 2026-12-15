import Kernel.Higher.Reduction

/-! Universe substitution commutes with weakening and ordinary
substitution. Use these laws to certify a head computation once and
specialize it to arbitrary universe levels. -/
namespace Jihoo.Higher
namespace Level

theorem inst_param (u : Level) : (param 0).inst [u] = u := by
  rcases u with ⟨n,xs⟩
  change Level.join (Level.plus ⟨n,xs⟩ 0) ⟨0,[]⟩ = _
  simp [Level.plus, Level.join]

private theorem join_assoc (a b c : Level) : (a.join b).join c = a.join (b.join c) := by
  simp [join, Nat.max_assoc]

private theorem plus_join (u v : Level) (k : Nat) :
    (u.join v).plus k = (u.plus k).join (v.plus k) := by
  simp [plus, join, Nat.add_max_add_right]

private theorem plus_plus (u : Level) (j k : Nat) :
    (u.plus j).plus k = u.plus (j+k) := by
  simp [plus, Function.comp_def, Nat.add_assoc]

private theorem step (us : List Level) (n i j : Nat) (xs : List (Nat × Nat)) :
    (mk n ((i,j) :: xs)).inst us = ((us.getD i 0).plus j).join ((mk n xs).inst us) := rfl

theorem inst_join (us : List Level) (u v : Level) :
    (u.join v).inst us = (u.inst us).join (v.inst us) := by
  obtain ⟨n,xs⟩ := u
  obtain ⟨m,ys⟩ := v
  induction xs generalizing n with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨a,b⟩ := y
      change (mk (max n m) ((a,b)::ys)).inst us =
        (mk n []).join ((mk m ((a,b)::ys)).inst us)
      rw [step, step us m]
      change (mk (max n m) ys).inst us = (mk n []).join ((mk m ys).inst us) at ih
      rw [ih]
      simp [join, Nat.max_left_comm]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    change (mk (max n m) ((a,b)::(xs++ys))).inst us = _
    rw [step,step us n,join_assoc]
    exact congrArg (join _) (ih n)

theorem inst_plus (us : List Level) (u : Level) (k : Nat) :
    (u.plus k).inst us = (u.inst us).plus k := by
  obtain ⟨n,xs⟩ := u
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    change (mk (n+k) ((a,b+k) :: ((mk n xs).plus k).vars)).inst us = _
    rw [step,step us n,plus_join,plus_plus]
    exact congrArg (join _) ih

theorem inst_inst (us vs : List Level) (u : Level) :
    (u.inst us).inst vs = u.inst (us.map (Level.inst vs)) := by
  obtain ⟨n,xs⟩ := u
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [step, step (us.map _), inst_join, inst_plus, ih]
    have h : (us.getD a 0).inst vs = (us.map (Level.inst vs)).getD a 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases us[a]? <;> rfl
    rw [h]

end Level

namespace Term

private theorem fixedDepth (l : Level → Level) (t : Term) (n m i j : Nat) :
    visit l (fun _ _ => var) (fun _ => id) n m t =
      visit l (fun _ _ => var) (fun _ => id) i j t := by
  induction t generalizing n m i j <;> simp only [visit] <;> congr 1 <;> solve_by_elim

private theorem fuse (l u : Level → Level) (f g h : Nat → Nat → Nat → Term)
    (r s : Nat → Dim → Dim)
    (hv : ∀ n m i, visit u g s n m (f n m i) = h n m i)
    (n m : Nat) (t : Term) :
    visit u g s n m (visit l f r n m t) =
    visit (u ∘ l) h (fun b => s b ∘ r b) n m t := by
  induction t generalizing n m <;> simp only [visit,List.map_map,Function.comp_apply, *]

theorem levels_levels (t : Term) (us vs : List Level) :
    (t.levels us).levels vs = t.levels (us.map (Level.inst vs)) := by
  have h : Level.inst vs ∘ Level.inst us = Level.inst (us.map (Level.inst vs)) :=
    funext (Level.inst_inst us vs)
  unfold levels
  rw [fuse _ _ _ _ (fun _ _ => var) _ _ (fun _ _ _ => rfl), h]
  rfl

theorem levels_raise (t : Term) (n m : Nat) (us : List Level) :
    (t.raise n m).levels us = (t.levels us).raise n m := by
  unfold raise levels
  split
  · rfl
  · let v := fun a (_ : Nat) i => var (if i < a then i else i+n)
    rw [fuse _ _ _ _ v _ _ (fun _ _ _ => rfl),
      fuse (Level.inst us) _ _ _ v _ _ (fun _ _ _ => rfl)]
    rfl

theorem levels_inst (b x : Term) (us : List Level) :
    (b.inst x).levels us = (b.levels us).inst (x.levels us) := by
  let v := fun (a : Term) n m i =>
    if i < n then var i else if i == n then a.raise n m else var (i-1)
  have h : ∀ n m i, visit (Level.inst us) (fun _ _ => var) (fun _ => id) n m (v x n m i) =
      v (x.levels us) n m i := by
    intro n m i
    rw [fixedDepth _ _ n m 0 0]
    unfold v
    split
    · rfl
    split
    · exact levels_raise x n m us
    rfl
  unfold inst levels
  rw [fuse _ _ _ _ _ _ _ h,
    fuse (Level.inst us) _ _ _ (v (x.levels us)) _ _ (fun _ _ _ => rfl)]
  rfl

theorem levels_lam (b : Term) (us : List Level) :
    (lam b).levels us = lam (b.levels us) := congrArg lam (fixedDepth _ b 1 0 0 0)

end Term

/-- A reduction valid after every substitution of universe levels.
Only the head operations needed to expose the map of an equivalence
are required here. The proof of a uniform step uses the ordinary
reduction rules, with no additional computation axioms. -/
def Uniform (W : World) (x y : Term) :=
  ∀ us : List Level, Red W (x.levels us) (y.levels us)

namespace Uniform
variable {W : World}

theorem delta {i : Nat} {d : Defn} {ls : List Level} (h : W.defs[i]? = some d) :
    Uniform W (.ref i ls) (d.value.levels ls) := by
  intro us
  rw [Term.levels_levels]
  exact .delta h

theorem beta {f b x : Term} (h : Uniform W f (.lam b)) :
    Uniform W (.app f x) (b.inst x) := by
  intro us
  have hf := h us
  rw [Term.levels_lam] at hf
  rw [Term.levels_inst]
  exact (Red.app hf).trans .beta

theorem first {p a b : Term} (h : Uniform W p (.pair a b)) :
    Uniform W (.fst p) a := fun us => (Red.fst (h us)).trans .first

theorem trans {a b c : Term} (h : Uniform W a b) (k : Uniform W b c) :
    Uniform W a c := fun us => (h us).trans (k us)

end Uniform

def expose (W : World) : Nat → (t : Term) → Option { u // Uniform W t u }
  | 0,_ => none
  | n+1,.ann _ x => do
    let ⟨_,e⟩ ← expose W n x
    return ⟨_,fun us => Red.ann.trans (e us)⟩
  | n+1,.ref k ls => do
    match h : W.defs[k]? with
    | none => none
    | some d =>
      let ⟨_,e⟩ ← expose W n (d.value.levels ls)
      return ⟨_,(Uniform.delta h).trans e⟩
  | n+1,.app f x => do
    let ⟨.lam b,h⟩ ← expose W n f | none
    let ⟨_,e⟩ ← expose W n (b.inst x)
    return ⟨_,(Uniform.beta h).trans e⟩
  | n+1,.fst p => do
    let ⟨.pair a _,h⟩ ← expose W n p | none
    let ⟨_,e⟩ ← expose W n a
    return ⟨_,(Uniform.first h).trans e⟩
  | _+1,t => some ⟨t,fun _ => .refl⟩

end Jihoo.Higher
