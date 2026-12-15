import Kernel.Kan.Equivalence

/-! Normal sections are precisely abstractions of normal bodies in
    the extended dimension context. This construction binds dimension
    zero of the code and of each value in its enumeration. -/
namespace Jihoo.Kan
open Tm

namespace Code
def lines (a : Code) : Code where
  ty := line a.ty
  level := a.level
  typed := .line a.typed
  normal := a.normal

variable {a : Code}

def bind (x : a.Elem) : a.lines.Elem :=
  ⟨dlam x.val, .dlam x.property.1, x.property.2⟩

private theorem body {t : Tm} (h : HasType [] (dlam t) a.lines.ty) :
    HasType [] t a.ty := by
  obtain ⟨_,ht,c⟩ := h.dlam_inv
  exact ht.conv c.line_inv a.typed

def unbind (p : a.lines.Elem) : a.Elem := by
  obtain ⟨t,h,n⟩ := p
  have e := Atomic.nil.line h n
  cases t <;> cases e
  exact ⟨_,body h,n⟩

@[simp] theorem unbind_bind (x : a.Elem) : unbind (bind x) = x := rfl

@[simp] theorem bind_unbind (p : a.lines.Elem) : bind (unbind p) = p := by
  obtain ⟨t,h,n⟩ := p
  have e := Atomic.nil.line h n
  cases t <;> cases e
  rfl

def lineIso (a : Code) : Iso a.Elem a.lines.Elem :=
  ⟨bind, unbind, unbind_bind, bind_unbind⟩

end Code

private def bodyAt (t : Tm) := dapp t.dwk (Dim.var 0)

private theorem bind_inst {f : Tm → Tm} (inst : ∀ t u, (f t).inst u = f (t.inst u)) (t u : Tm) :
    (dlam (f (bodyAt t))).inst u = dlam (f (bodyAt (t.inst u))) := by
  have e : dwk ∘ single u = single u.dwk := by funext i; cases i <;> rfl
  rw [Tm.inst, Tm.subst, e, ← Tm.inst, inst]
  rw [bodyAt,bodyAt,dwk,dsub_inst]
  rfl

private theorem bodyAt_conv {a : Code} {t : Tm} {x : a.Elem} (h : Conv t (Code.bind x).val) :
    Conv (bodyAt t) x.val := by
  have c := (h.dsub Dim.shift).map (dapp · (Dim.var 0)) Par.dapp
  have idim : Dim.cons (Dim.var 0) Dim.shift = Dim.var := by funext k; cases k <;> rfl
  apply c.trans
  change Conv (dapp (dlam x.val).dwk (Dim.var 0)) _
  apply (Par.dbeta (.refl _)).steps.conv.trans
  rw [dinst,dsub_dsub,Dim.up_cons,idim,dsub_id]

/-- Expose the body at a fresh dimension. In general, sampling the
    two endpoints would lose information about a section. -/
def Probe.lines {a : Code} (s : Probe a) : Probe a.lines where
  expand t := dlam (s.expand (bodyAt t))
  typed h := .dlam (s.typed (HasType.generic h))
  inst := bind_inst s.inst
  covers p h := by
    rw [← Code.bind_unbind p] at h ⊢
    exact (s.covers _ (bodyAt_conv h)).map dlam Par.dlam

def Splitter.lines {a : Code} (s : Splitter a) : Splitter a.lines where
  set k b t := dlam (s.set k b (bodyAt t))
  inst k b := bind_inst (s.inst k b)
  covers k p := by
    rw [← Code.bind_unbind p]
    obtain ⟨b,c⟩ := s.covers k (Code.unbind p)
    exact ⟨b,fun t h => (c (bodyAt t) (bodyAt_conv h)).map dlam Par.dlam⟩
  sample f := Code.bind (s.sample f)

def Decoder.lines {a : Code} (d : Decoder a) : Decoder a.lines where
  decode r := Code.bind <$> d.decode r
  left p := by
    have e : p.val.erase = (Code.unbind p).val.erase := by
      conv => lhs; rw [← Code.bind_unbind p]
      rfl
    rw [e,d.left]
    exact congrArg some (Code.bind_unbind p)

def Enumeration.lines {a : Code} (xs : Enumeration a) : Enumeration a.lines where
  rowHint := xs.rowHint
  probe := xs.probe.lines
  splitter := xs.splitter.map Splitter.lines
  rows _ := xs.values.map Code.bind
  all := fun {_ P} verify =>
    (xs.all (P := fun x => P (Code.bind x)) fun x => verify (Code.bind x)).adapt (by
      constructor
      · intro h p
        rw [← Code.bind_unbind p]
        exact h _
      · exact fun h x => h (Code.bind x))
  decoder := xs.decoder.map Decoder.lines
  table := xs.table.reindex (Code.lineIso a).symm
  covers p := List.mem_map.mpr ⟨_,xs.covers _,Code.bind_unbind p⟩

variable {a : Code}

/-- For a constant family, extending a value and sampling a section
    both reduce to identity after erasure. -/
def Program.extend (e : a.ty.dwk = a.ty) : Program a a.lines :=
  .ofTyped (t := lam a.ty (dlam (var 0))) (by
    apply HasType.lam a.typed
    apply HasType.dlam
    change HasType [a.ty.dwk] (var 0) a.ty
    rw [e]
    exact a.input)

def Program.sample (e : a.ty.dwk = a.ty) (r : Dim) : Program a.lines a :=
  .ofTyped (t := lam a.lines.ty (dapp (var 0) r)) (by
    apply HasType.lam a.lines.typed
    have v : HasType [a.lines.ty] (var 0) (line a.ty) := a.lines.input
    have s := HasType.dapp (r := r) v
    have eq : a.ty.dinst r = a.ty := by
      simpa only [e] using dinst_dwk (t := a.ty) (r := r)
    rw [eq] at s
    exact s)

def Equivalence.sections (d : Decoder a) (e : a.ty.dwk = a.ty) (r : Dim) :
    Equivalence a.lines a :=
  .ofErasedId d.lines d (.sample e r) (.extend e) (.refl _) (.refl _)

end Jihoo.Kan
