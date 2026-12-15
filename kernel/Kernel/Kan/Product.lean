import Kernel.Kan.Equivalence

/-! Products give larger finite types without introducing new syntax.
    Their elements are pairs of normal forms with a forced annotation. -/
namespace Jihoo.Kan
open Tm

namespace Code

def prod (a b : Code) : Code where
  ty := sigma a.ty b.ty
  level := max a.level b.level
  typed := .sigma a.typed (b.typed.inContext _)
  normal := by simp [Tm.normal, a.normal, b.normal]

variable {a b : Code}

def pack (x : a.Elem) (y : b.Elem) : (a.prod b).Elem :=
  ⟨pair x.val y.val b.ty,
    .pair x.property.1 (b.typed.inContext _) (by rw [b.typed.inst_closed]; exact y.property.1),
    by simp [Tm.normal, x.property.2, y.property.2, b.normal]⟩

private theorem fields {x y s : Tm} (h : HasType [] (pair x y s) (a.prod b).ty)
    (n : (pair x y s).normal) :
    (HasType [] x a.ty ∧ x.normal) ∧ (HasType [] y b.ty ∧ y.normal) ∧ s = b.ty := by
  obtain ⟨d,hx,hy,e⟩ := h.pair_inv
  obtain ⟨ea,eb⟩ := e.sigma_inv
  simp only [Tm.normal, Bool.and_eq_true] at n
  have eq := eb.normal n.2 b.normal
  rw [eq, b.typed.inst_closed] at hy
  exact ⟨⟨hx.conv ea a.typed,n.1.1⟩,⟨hy,n.1.2⟩,eq⟩

def unpack (z : (a.prod b).Elem) : a.Elem × b.Elem := by
  obtain ⟨t,h,n⟩ := z
  have shape := Atomic.nil.pair h n
  cases t <;> cases shape
  exact (⟨_,(fields h n).1⟩,⟨_,(fields h n).2.1⟩)

theorem surj (z : (a.prod b).Elem) : ∃ x y, z = pack x y := by
  obtain ⟨t,h,n⟩ := z
  have shape := Atomic.nil.pair h n
  cases t <;> cases shape
  obtain ⟨hx,hy,rfl⟩ := fields h n
  exact ⟨⟨_,hx⟩,⟨_,hy⟩,rfl⟩

@[simp] theorem unpack_pack (x : a.Elem) (y : b.Elem) : unpack (pack x y) = (x,y) := rfl

@[simp] theorem pack_unpack (z : (a.prod b).Elem) : pack (unpack z).1 (unpack z).2 = z := by
  obtain ⟨x,y,rfl⟩ := surj z
  rfl

def pairIso (a b : Code) : Iso (a.prod b).Elem (a.Elem × b.Elem) :=
  ⟨unpack, fun p => pack p.1 p.2, pack_unpack, fun _ => rfl⟩

end Code

private theorem pair_conv {a b : Code} {u v : Tm} {x : a.Elem} {y : b.Elem}
    (hx : Conv u x.val) (hy : Conv v y.val) : Conv (pair u v b.ty) (Code.pack x y).val :=
  (hx.map (fun t => pair t v b.ty) (fun g => .pair g (.refl _) (.refl _))).trans
    (hy.map (fun t => pair x.val t b.ty) (fun g => .pair (.refl _) g (.refl _)))

/-- Expose both fields of a symbolic pair before running the programs.
    Plain conversion of an open variable does not include pair eta. -/
def Probe.prod {a b : Code} (l : Probe a) (r : Probe b) : Probe (a.prod b) where
  expand t := pair (l.expand (fst t)) (r.expand (snd t)) b.ty
  typed h := by
    have z := HasType.snd h
    rw [b.typed.inst_closed] at z
    exact .pair (l.typed (.fst h)) (b.typed.inContext _)
      (by rw [b.typed.inst_closed]; exact r.typed z)
  inst t u := by
    change pair ((l.expand (fst t)).inst u) ((r.expand (snd t)).inst u)
      (b.ty.subst (up (single u))) = _
    rw [l.inst,r.inst,b.typed.subst_closed]
    rfl
  covers z h := by
    obtain ⟨x,y,rfl⟩ := Code.surj z
    have hx := l.covers x ((h.map fst Par.fst).trans (Par.first (.refl _)).steps.conv)
    have hy := r.covers y ((h.map snd Par.snd).trans (Par.second (.refl _)).steps.conv)
    exact pair_conv (x := x) (y := y) hx hy

/-- Refine one projection and leave the other open. -/
def Splitter.prod {a b : Code} (l : Splitter a) (r : Splitter b) : Splitter (a.prod b) where
  set
    | [], _, t => t
    | false :: k, d, t => pair (l.set k d (fst t)) (snd t) b.ty
    | true :: k, d, t => pair (fst t) (r.set k d (snd t)) b.ty
  inst k d t u := by
    rcases k with _ | ⟨_|_,k⟩
    · rfl
    · change pair ((l.set k d (fst t)).inst u) _ (b.ty.subst (up (single u))) = _
      rw [l.inst,b.typed.subst_closed]
      rfl
    · change pair _ ((r.set k d (snd t)).inst u) (b.ty.subst (up (single u))) = _
      rw [r.inst,b.typed.subst_closed]
      rfl
  covers k z := by
    obtain ⟨x,y,rfl⟩ := Code.surj z
    rcases k with _ | ⟨_|_,k⟩
    · exact ⟨false,fun _ h => h⟩
    · obtain ⟨d,c⟩ := l.covers k x
      refine ⟨d,fun t h => pair_conv (x := x) (y := y) (c (fst t) ?_) ?_⟩
      · exact (h.map fst Par.fst).trans (Par.first (.refl _)).steps.conv
      · exact (h.map snd Par.snd).trans (Par.second (.refl _)).steps.conv
    · obtain ⟨d,c⟩ := r.covers k y
      refine ⟨d,fun t h => pair_conv (x := x) (y := y) ?_ (c (snd t) ?_)⟩
      · exact (h.map fst Par.fst).trans (Par.first (.refl _)).steps.conv
      · exact (h.map snd Par.snd).trans (Par.second (.refl _)).steps.conv
  sample f := Code.pack (l.sample (fun k => f (false :: k))) (r.sample (fun k => f (true :: k)))

def Decoder.prod {a b : Code} (d : Decoder a) (e : Decoder b) : Decoder (a.prod b) where
  decode
    | .pair x y => Code.pack <$> d.decode x <*> e.decode y
    | _ => none
  left z := by
    obtain ⟨x,y,rfl⟩ := Code.surj z
    simp [Code.pack, Tm.erase, d.left, e.left]
    rfl

def Enumeration.prod {a b : Code} (xs : Enumeration a) (ys : Enumeration b) :
    Enumeration (a.prod b) where
  probe := xs.probe.prod ys.probe
  splitter := Splitter.prod <$> xs.splitter <*> ys.splitter
  rowHint := xs.rowHint * ys.rowHint
  rows _ :=
    let right := ys.values
    xs.values.flatMap fun x => right.map (Code.pack x)
  all := fun {_ P} verify =>
    (xs.all (P := fun x => ∀ y, P (Code.pack x y)) fun x =>
      ys.all (P := fun y => P (Code.pack x y)) fun y => verify (Code.pack x y)).adapt (by
        constructor
        · intro h z
          obtain ⟨x,y,rfl⟩ := Code.surj z
          exact h x y
        · exact fun h x y => h (Code.pack x y))
  decoder := Decoder.prod <$> xs.decoder <*> ys.decoder
  table := (xs.table.prod ys.table).reindex (Code.pairIso a b)
  covers z := by
    obtain ⟨x,y,rfl⟩ := Code.surj z
    exact List.mem_flatMap.mpr ⟨x,xs.covers x,List.mem_map.mpr ⟨y,ys.covers y,rfl⟩⟩

end Jihoo.Kan
