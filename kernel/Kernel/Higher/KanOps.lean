import Kernel.Higher.Term

/-! Computation under dependent binders. For a transport family,
dimension zero is the direction of travel. The argument of a PathP
adds one more dimension, independent of this direction. -/
namespace Jihoo.Higher.Term

private abbrev i := Dim.var 0
private abbrev j := Dim.var 1

/-- Replace the last variable by a term in a context of the same
length. This simultaneously changes the domain of that variable. -/
private def replace (b x : Term) :=
  visit id (fun n m k => if k == n then x.raise n m else var k)
    (fun _ => Dim.var) 0 0 b

/-- Take a subinterval with a free coordinate and a fresh binder. -/
private def segment (a : Term) (r : Dim) :=
  a.dsub (Dim.cons r (fun k => Dim.var (k+2)))

def toPoint (a : Term) (φ : Dim) (x : Term) : Term :=
  .coe (segment a (j.meet i)) (φ.wk.join i.rev) x.dwk

private def fromPoint (a : Term) (φ : Dim) (x : Term) : Term :=
  .coe (segment a (j.join i.rev)) (φ.wk.join i) x.dwk

def coePi (a b : Term) (φ : Dim) (f : Term) : Term :=
  let arg := fromPoint a.wk φ (.var 0)
  .lam (.coe (b.replace arg) φ (.app f.wk (arg.dinst Dim.zero)))

def coeSigma (a b : Term) (φ : Dim) (p : Term) : Term :=
  let first := toPoint a φ (.fst p)
  .pair (.coe a φ (.fst p)) (.coe (b.inst first) φ (.snd p))

/-- Act inside every wall abstraction, in the context extended by
the direction of composition. -/
def mapWalls (f : Term → Term) : Term → Term
  | .cons φ (.line t) w => .cons φ (.line (f t)) (mapWalls f w)
  | _ => .nil

/-- Heterogeneous composition sends each point on a wall along the
remaining segment to the target type, then composes there. -/
def comp (a w x : Term) : Term :=
  let forward := fun u => coe (segment a (j.join i)) i u
  .hfill (a.dinst Dim.one) (w.mapWalls forward) (.coe a .zero x) .one

private def swap : Nat → Dim
  | 0 => j
  | 1 => i
  | n+2 => Dim.var (n+2)

def coePath (a x y : Term) (φ : Dim) (p : Term) : Term :=
  let u := atp p.dwk i (x.dinst Dim.zero).dwk (y.dinst Dim.zero).dwk
  let w := cons φ.wk (.line u.dwk)
    (.cons i.rev (.line (x.dsub (Dim.up Dim.shift)))
      (.cons i (.line (y.dsub (Dim.up Dim.shift))) .nil))
  .line (comp (a.dsub swap) w u)

def fillPi (b w x : Term) (r : Dim) : Term :=
  let walls := w.wk.mapWalls (fun u => .app u (.var 0))
  .lam (.hfill b walls (.app x.wk (.var 0)) r)

def fillPath (a x y w p : Term) (r : Dim) : Term :=
  let walls := w.dwk.mapWalls fun u => .atp u j (x.raise 0 2) (y.raise 0 2)
  let ends := cons i.rev (.line (x.raise 0 2)) (.cons i (.line (y.raise 0 2)) walls)
  .line (.hfill a ends (.atp p.dwk i x.dwk y.dwk) r.wk)

/-- Evaluate a filling at r by composing a tube shortened to r,
with an additional stationary side where r is zero. -/
def cut (w x : Term) (r : Dim) : Term :=
  if r = Dim.one then w else
    .cons r.rev (.line x.dwk) (w.mapWalls fun u =>
      u.dsub (Dim.cons (r.wk.meet i) Dim.shift))

/-- General dependent filling uses the family up to the requested
coordinate. The extra face added by cut recovers the original cap. -/
def fillAt (a w x : Term) (r : Dim) :=
  comp (a.dsub (Dim.cons (i.meet r.wk) Dim.shift)) (cut w x r) x

def fillSigma (a b w p : Term) (r : Dim) : Term :=
  let first := hfill a (w.mapWalls fst) (.fst p) r
  let ws := cut w p r
  let lineA := hfill a.dwk (ws.mapWalls fst).dwk (.fst p.dwk) i
  .pair first (comp (b.dwk.inst lineA) (ws.mapWalls snd) (.snd p))

/-- To eliminate a formal composition, use the source filling in the
motive. Recursion on the original sides and cap gives a dependent
composition in that family. -/
def elimFill (h : Nat) (m cases w x : Term) (r : Dim) : Term :=
  let ws := cut w x r
  let lineA := hfill (.hit h) ws.dwk x.dwk i
  let side := ws.mapWalls fun u => .elim h m.dwk cases.dwk u
  comp (m.dwk.inst lineA) side (.elim h m cases x)

end Jihoo.Higher.Term
