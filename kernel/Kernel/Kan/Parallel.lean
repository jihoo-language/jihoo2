import Kernel.Kan.Route
import Kernel.Kan.Product

/-! Reversible changes to products use the component proofs directly.
    No enumeration of the product, or even of its factors, is needed. -/
namespace Jihoo.Kan
open Tm

variable {a b c d : Code}

namespace Program

def first (a b : Code) : Program (a.prod b) a where
  term := lam (a.prod b).ty (fst (var 0))
  typed := .lam (a.prod b).typed (.fst (a.prod b).input)
  run x := (Code.unpack x).1
  runs x := by
    obtain ⟨x,y,rfl⟩ := Code.surj x
    exact .step (.beta (.refl _) (.refl _)) (Par.first (.refl _)).steps

def second (a b : Code) : Program (a.prod b) b where
  term := lam (a.prod b).ty (snd (var 0))
  typed := by
    have e := HasType.snd (a.prod b).input
    rw [b.typed.inst_closed] at e
    exact .lam (a.prod b).typed e
  run x := (Code.unpack x).2
  runs x := by
    obtain ⟨x,y,rfl⟩ := Code.surj x
    exact .step (.beta (.refl _) (.refl _)) (Par.second (.refl _)).steps

@[simp] theorem run_first (x : a.Elem) (y : b.Elem) :
    (first a b).run (Code.pack x y) = x := rfl

@[simp] theorem run_second (x : a.Elem) (y : b.Elem) :
    (second a b).run (Code.pack x y) = y := rfl

private def both (p : Program a b) (q : Program a c) :=
  pair (app p.term (var 0)) (app q.term (var 0)) c.ty

private theorem pairTyped (p : Program a b) (q : Program a c) :
    HasType [] (lam a.ty (p.both q)) (a.arr (b.prod c)) :=
  .lam a.typed (.pair (p.under a.input) (c.typed.inContext _)
    (by rw [c.typed.inst_closed]; exact q.under a.input))

def pairWith (p : Program a b) (q : Program a c) : Program a (b.prod c) where
  term := lam a.ty (p.both q)
  typed := p.pairTyped q
  info := p.pairSummary q
  form := p.combine ((p.pairTyped q).normalizes .nil)
    (fun f g => lam a.ty (pair (app f (var 0)) (app g (var 0)) c.ty))
    (fun u v => .lam (.refl _) (.pair (.app u (.refl _)) (.app v (.refl _)) (.refl _))) q rfl
  run x := Code.pack (p.run x) (q.run x)
  runs x := by
    refine .step (.beta (.refl _) (.refl _)) ?_
    change Steps (pair (app (p.term.inst x.val) x.val) (app (q.term.inst x.val) x.val)
      (c.ty.subst (up (single x.val)))) _
    rw [p.typed.inst_closed,q.typed.inst_closed,c.typed.subst_closed]
    exact ((p.runs x).map (fun u => pair u _ _) (fun h => .pair h (.refl _) (.refl _))).trans
      ((q.runs x).map (fun v => pair _ v _) (fun h => .pair (.refl _) h (.refl _)))

@[simp] theorem run_pairWith (p : Program a b) (q : Program a c) (x : a.Elem) :
    (p.pairWith q).run x = Code.pack (p.run x) (q.run x) := rfl

def prod (p : Program a b) (q : Program c d) : Program (a.prod c) (b.prod d) :=
  ((first a c).trans p).pairWith ((second a c).trans q)

@[simp] theorem run_prod (p : Program a b) (q : Program c d) (x : a.Elem) (y : c.Elem) :
    (p.prod q).run (Code.pack x y) = Code.pack (p.run x) (q.run y) := rfl

def swap (a b : Code) : Program (a.prod b) (b.prod a) :=
  (second a b).pairWith (first a b)

def assoc (a b c : Code) : Program ((a.prod b).prod c) (a.prod (b.prod c)) :=
  let xy := first (a.prod b) c
  (xy.trans (first a b)).pairWith
    ((xy.trans (second a b)).pairWith (second (a.prod b) c))

def unassoc (a b c : Code) : Program (a.prod (b.prod c)) ((a.prod b).prod c) :=
  let yz := second a (b.prod c)
  ((first a (b.prod c)).pairWith (yz.trans (first b c))).pairWith (yz.trans (second b c))

end Program

namespace Equivalence

def prod (p : Equivalence a b) (q : Equivalence c d) :
    Equivalence (a.prod c) (b.prod d) where
  forward := p.forward.prod q.forward
  backward := p.backward.prod q.backward
  left z := by
    obtain ⟨x,y,rfl⟩ := Code.surj z
    rw [Program.run_prod,Program.run_prod,p.left,q.left]
  right z := by
    obtain ⟨x,y,rfl⟩ := Code.surj z
    rw [Program.run_prod,Program.run_prod,p.right,q.right]

def swap (a b : Code) : Equivalence (a.prod b) (b.prod a) where
  forward := .swap a b
  backward := .swap b a
  left z := by obtain ⟨_,_,rfl⟩ := Code.surj z; rfl
  right z := by obtain ⟨_,_,rfl⟩ := Code.surj z; rfl

def assoc (a b c : Code) : Equivalence ((a.prod b).prod c) (a.prod (b.prod c)) where
  forward := .assoc a b c
  backward := .unassoc a b c
  left t := by
    obtain ⟨xy,_,rfl⟩ := Code.surj t
    obtain ⟨_,_,rfl⟩ := Code.surj xy
    rfl
  right t := by
    obtain ⟨_,yz,rfl⟩ := Code.surj t
    obtain ⟨_,_,rfl⟩ := Code.surj yz
    rfl

end Equivalence

namespace Route

def prod (p : Route a b) (q : Route c d) : Route (a.prod c) (b.prod d) :=
  .ua (p.code.prod q.code)

def swap (a b : Code) : Route (a.prod b) (b.prod a) := .ua (.swap a b)

def assoc (a b c : Code) : Route ((a.prod b).prod c) (a.prod (b.prod c)) := .ua (.assoc a b c)

theorem transport_prod (p : Route a b) (q : Route c d) (x : a.Elem) (y : c.Elem) :
    Code.family.transport (p.prod q).path (Code.pack x y) =
      Code.pack (Code.family.transport p.path x) (Code.family.transport q.path y) := by
  rw [transport,transport,transport]
  rfl

end Route
end Jihoo.Kan
