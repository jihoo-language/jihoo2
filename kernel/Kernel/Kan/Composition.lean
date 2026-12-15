import Kernel.Kan.Path

/-! A composition square is obtained by filling along the right edge.
    Its top edge is the composite and its action follows from the square. -/
namespace Jihoo.Kan
universe u v w
variable {G : Space.{u,v}} {x y z a : G.Obj}

abbrev Square (G : Space) := Cube G (Dim × Dim)

namespace Square
def row (c : Square G) (r : Dim) := c.reindex fun i => (i,r)
def col (c : Square G) (r : Dim) := c.reindex fun j => (r,j)

structure Boundary (c : Square G) (bot : Path G x y) (right : Path G y z)
    (left : Path G x a) (top : Path G a z) : Prop where
  bottom : row c Dim.zero = bot.line
  right : col c Dim.one = right.line
  left : col c Dim.zero = left.line
  top : row c Dim.one = top.line

private theorem arrow (p : Path G x y) (c : Cube G Dim) (e : c = p.line)
    (h : c.obj Dim.zero = x) (k : c.obj Dim.one = y) :
    p.arrow = c.route Dim.zero Dim.one h k := by subst c; rfl

/-- Either route between the two opposite corners gives the diagonal. -/
theorem Boundary.commutes {c : Square G} {p : Path G x y} {q : Path G y z}
    {l : Path G x a} {r : Path G a z} (h : Boundary c p q l r) :
    G.comp p.arrow q.arrow = G.comp l.arrow r.arrow := by
  have hx : c.obj (Dim.zero,Dim.zero) = x := by
    change (row c Dim.zero).obj Dim.zero = x; rw [h.bottom, p.zero]
  have hy : c.obj (Dim.one,Dim.zero) = y := by
    change (row c Dim.zero).obj Dim.one = y; rw [h.bottom, p.one]
  have ha : c.obj (Dim.zero,Dim.one) = a := by
    change (row c Dim.one).obj Dim.zero = a; rw [h.top, r.zero]
  have hz : c.obj (Dim.one,Dim.one) = z := by
    change (row c Dim.one).obj Dim.one = z; rw [h.top, r.one]
  rw [arrow p _ h.bottom hx hy, arrow q _ h.right hy hz, arrow l _ h.left hx ha,
    arrow r _ h.top ha hz]
  exact (c.route_seq _ _ _ hx hy hz).trans (c.route_seq _ _ _ hx ha hz).symm

end Square

namespace Path

variable (p : Path G x y) (q : Path G y z)

private def rightWall : Wall p.line where
  face i := decide (i = Dim.one)
  side _ h := (Ray.ofCube q.line).change
    (q.zero.trans (p.one.symm.trans (congrArg p.line.obj (of_decide_eq_true h).symm)))

def horn : Box p.line := Box.single (rightWall p q)

theorem left : Square.col (horn p q).hfill Dim.zero = Cube.const G Dim x := by
  have h : ¬ (rightWall p q).face Dim.zero := by
    change ¬ decide (Dim.zero = Dim.one) = true
    decide
  unfold Square.col horn
  rw [Box.vertical, Box.single_off _ h, Ray.line_stay, p.zero]

theorem right : Square.col (horn p q).hfill Dim.one = q.line := by
  have h : (rightWall p q).face Dim.one := by simp [rightWall]
  unfold Square.col
  rw [(horn p q).side (w := rightWall p q) (by simp [horn, Box.single]) h]
  simp [rightWall]

def trans : Path G x z where
  line := (horn p q).hcomp
  zero := congrArg (fun c => Cube.obj c Dim.one) (left p q)
  one := (congrArg (fun c => Cube.obj c Dim.one) (right p q)).trans q.one

theorem square : Square.Boundary (horn p q).hfill p q (refl G x) (p.trans q) :=
  ⟨(horn p q).bottom, right p q, left p q, rfl⟩

@[simp] theorem arrow_trans : (p.trans q).arrow = G.comp p.arrow q.arrow := by
  simpa using (square p q).commutes.symm

end Path

theorem Family.transport_trans (A : Family.{u,v,w} G) (p : Path G x y) (q : Path G y z)
    (a : A.fiber x) :
    A.transport (p.trans q) a = A.transport q (A.transport p a) := by
  simp only [Family.transport, Path.arrow_trans, A.move_comp]

def PathP.trans {A : Family.{u,v,w} G} {p : Path G x y} {q : Path G y z}
    {a : A.fiber x} {b : A.fiber y} {d : A.fiber z} (u : PathP A p a b) (v : PathP A q b d) :
    PathP A (p.trans q) a d :=
  let e : A.transport (p.trans q) a = d := by rw [A.transport_trans, u.result, v.result]
  e ▸ PathP.lift A (p.trans q) a

end Jihoo.Kan
