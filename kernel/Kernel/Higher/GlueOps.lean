import Kernel.Higher.KanOps

/-! Glue and compositions of universes have the same box geometry.
A Glue wall supplies an equivalence to the base. A universe wall
supplies a line of types, with transport backwards as its map. -/
namespace Jihoo.Higher.Term

/-- The arms are ordered only for evaluation. The checker compares
every pair of overlapping arms before using a system. -/
def active? : Term → Option Term
  | .cons r t w => if r = Dim.one then some t else w.active?
  | _ => none

private abbrev i := Dim.var 0
private abbrev j := Dim.var 1
private abbrev Walls := List (Dim × Term)

private def walls : Term → Walls
  | .cons r t w => if r = .zero then walls w else (r,t) :: walls w
  | _ => []

private def system (ws : Walls) (tail := Term.nil) : Term :=
  ws.foldr (fun (r,u) w => .cons r u w) tail

private def box? : Term → Option (Term × Term)
  | .glue a w => some (a,w)
  | .hfill (.univ _) w a r => if r = .one then some (a,w) else none
  | _ => none

private def reversed (a : Term) := a.dsub (Dim.cons i.rev Dim.shift)

def sideType : Term → Term
  | .pair a _ => a
  | .line a => a.dinst .one
  | _ => .nil

def toBase (patch x : Term) : Term :=
  match patch with
  | .pair _ e => .app (.fst e) x
  | .line a => .coe (reversed a) .zero x
  | _ => .nil

/-- On a total face the projection is just the specified map. -/
def faceMap? (q x : Term) : Option Term := do
  let (_,w) ← box? q
  return toBase (← w.active?) x

/-- Extend a partial element of a contractible fiber. Keep a
stationary wall at the center opposite the extent of this element. -/
private def equivFiber (t e a b : Term) (δ : Dim) (ps : Walls) : Term :=
  let c := app (.snd e) b
  let center := fst c
  if δ = Dim.zero then center else
    let w := ps.map fun (r,x) =>
      let v := pair x (.line b.dwk)
      let p := app (.snd c) v
      (r, line (.atp p.dwk i center.dwk v.dwk))
    .hfill (fiber t a (.fst e) b) (system w (.cons δ.rev (.line center.dwk) .nil)) center .one

/-- For a universe wall E : A → T, extend partial lifts of b : A
by filling E. Reversing this filler and the transport filler gives
the two ends of the homotopy witnessing membership in the fiber. -/
private def lineFiber (e b : Term) (δ : Dim) (ps : Walls) : Term :=
  let side := ps.map fun (r,x) => (r, line (fromPoint e .zero x))
  let ws := system side (.cons δ.rev (.line (toPoint e .zero b)) .nil)
  let f := if δ = Dim.zero then coe e .zero b else comp e ws b
  let g := fill e.dwk ws.dwk b.dwk i
  let back := fun u => segment u i.rev
  let start := cons i.rev (.line (back (fromPoint e .zero f)))
    (.cons i (.line (back g)) .nil)
  let fixed := ps.map fun (r,x) => (r.wk,line (back (fromPoint e .zero x)))
  .pair f (.line (comp (reversed e).dwk (system fixed start) f.dwk))

private structure Lift where
  base : Term
  value : Term
  extent : Dim
  partials : Walls

private def Lift.extend (l : Lift) : Term → Term
  | .pair t e => equivFiber t e l.base l.value l.extent l.partials
  | .line e => lineFiber e l.value l.extent l.partials
  | _ => .nil

/-- Work in the base first. A wall contributes a partial lift only
where its guard stays true with the transport direction still free.
The complement of the total extent recovers ordinary transport. -/
private def liftBox (q a w : Term) (ψ : Dim) (x : Term) : Lift := Id.run do
  let zero := unglue (q.dinst .zero) x
  let cap := coe a .zero zero
  let target := a.dinst .one
  let mut δ := ψ
  let mut paths := []
  let mut points := []
  if ψ ≠ .zero then
    paths := [(ψ, unglue q x.dwk)]
    points := [(ψ,x)]
  for (r,t) in walls w do
    let s := r.throughout
    if s ≠ .zero then
      let p := toPoint (sideType t) ψ x
      paths := (s, toBase t p) :: paths
      points := (s, p.dinst .one) :: points
      δ := δ.join s
  if δ = .zero then return ⟨target, cap, δ, []⟩
  let tube := paths.reverse.map fun (r,u) => (r, line (coe (segment a (j.join i)) i u))
  let ws := system tube (.cons δ.rev (.line cap.dwk) .nil)
  return ⟨target, hfill target ws cap .one, δ, points.reverse⟩

/-- Expose a transported element only if its target is an active wall. -/
def liftFace? (q : Term) (ψ : Dim) (x : Term) : Option Term := do
  let (a,w) ← box? q
  let t ← (w.dinst .one).active?
  return .fst ((liftBox q a w ψ x).extend t)

/-- Projection can observe a box even when there is no total wall.
Correct the base along the fiber paths, from the base value to the
images of the extended lifts. -/
private def projectCoe? (q : Term) (ψ : Dim) (x : Term) : Option Term := do
  let (a,w) ← box? q
  let l := liftBox q a w ψ x
  let tube := (walls (w.dinst .one)).map fun (r,t) =>
    let v := l.extend t
    let path := atp (snd v).dwk i.rev (toBase t (.fst v)).dwk l.value.dwk
    (r,line path)
  let fixed := if ψ = .zero then nil else cons ψ (.line l.value.dwk) .nil
  return .hfill l.base (system tube fixed) l.value .one

private def projectComp? (q w x : Term) : Option Term := do
  let (a,s) ← box? q
  let sides := w.mapWalls (fun u => unglue q.dwk u)
  let tube := (walls s).map fun (r,t) =>
    let p := hfill (sideType t).dwk w.dwk x.dwk i
    (r,line (toBase t.dwk p))
  return .hfill a (system tube sides) (.unglue q x) .one

def project? : Term → Option Term
  | .coe q ψ x => projectCoe? q ψ x
  | .hfill q w x r => if r = .one then projectComp? q w x else none
  | _ => none

end Jihoo.Higher.Term
