import Kernel.Kan.Family

/-! Type formers for set-valued families. A change to the first
    component of a pair also changes the type of the second. -/
namespace Jihoo.Kan.Family

universe u v w t
variable {G : Space.{u,v}} (A : Family.{u,v,w} G) (B : Family.{max u w,v,t} A.total)
variable {x y z : G.Obj}

abbrev PairAt (x : G.Obj) := (a : A.fiber x) × B.fiber (A.point x a)
abbrev FunAt (x : G.Obj) := (a : A.fiber x) → B.fiber (A.point x a)

def movePair (p : G.Hom x y) (s : A.PairAt B x) : A.PairAt B y :=
  ⟨A.move p s.1, B.move (A.lift p s.1) s.2⟩

theorem movePair_over (p : G.Hom x y) {a : A.fiber x} {b : A.fiber y}
    (h : A.move p a = b) (v : B.fiber (A.point x a)) :
    A.movePair B p ⟨a,v⟩ = ⟨b,B.move (A.over p h) v⟩ := by
  subst b
  rfl

def sigma : Family G where
  fiber := A.PairAt B
  move p := A.movePair B p
  move_id s := by
    obtain ⟨a,v⟩ := s
    rw [A.movePair_over B _ (A.move_id a)]
    exact congrArg (Sigma.mk a) (B.move_id v)
  move_comp p q s := by
    obtain ⟨a,v⟩ := s
    rw [A.movePair_over B _ (A.move_comp p q a)]
    exact congrArg (Sigma.mk _) (B.move_comp (A.lift p a) (A.lift q _) v)

def moveFun (p : G.Hom x y) (f : A.FunAt B x) : A.FunAt B y :=
  fun b => B.move (A.over p (A.right p b)) (f (A.move (G.inv p) b))

theorem moveFun_over (p : G.Hom x y) (f : A.FunAt B x) {a : A.fiber x} {b : A.fiber y}
    (h : A.move p a = b) :
    A.moveFun B p f b = B.move (A.over p h) (f a) := by
  have e : A.move (G.inv p) b = a := by rw [← h, A.left]
  subst a
  rfl

def pi : Family G where
  fiber := A.FunAt B
  move p := A.moveFun B p
  move_id f := by
    funext a
    rw [A.moveFun_over B _ _ (A.move_id a)]
    exact B.move_id (f a)
  move_comp p q f := by
    funext c
    let b := A.move (G.inv q) c
    let a := A.move (G.inv p) b
    have hp : A.move p a = b := A.right _ _
    have hq : A.move q b = c := A.right _ _
    have e : A.move (G.comp p q) a = c := by rw [A.move_comp, hp, hq]
    rw [A.moveFun_over B _ _ e, A.moveFun_over B _ _ hq, A.moveFun_over B _ _ hp]
    exact B.move_comp (A.over p hp) (A.over q hq) _

/-- Equality after transporting a function is equivalent to pointwise
    agreement on all related arguments. -/
theorem funExt (p : G.Hom x y) (f : A.FunAt B x) (g : A.FunAt B y) :
    (A.pi B).move p f = g ↔
      ∀ a b (h : A.move p a = b), B.move (A.over p h) (f a) = g b := by
  constructor
  · rintro rfl a b h
    exact (A.moveFun_over B p f h).symm
  · intro h
    funext b
    exact h _ b (A.right p b)

end Jihoo.Kan.Family
