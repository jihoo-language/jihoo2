import Kernel.Kan.Panel

/-! Check a finite system of guarded universe paths, construct its
    open box, and compute the type and value on the missing face. -/
namespace Jihoo.Kan

structure Tube (a : Code) where
  panels : List (Panel a)
  valid : Compatible (panels.map Panel.wall)

namespace Tube
variable {a : Code} {ps : List (Panel a)} {p : Panel a}

private theorem compatible_iff :
    Compatible (ps.map Panel.wall) ↔ ∀ s ∈ ps, ∀ t ∈ ps, s.Agrees t := by
  constructor
  · intro h s m t n θ hs ht
    exact (s.ray_eq t).mp (h θ s.wall (List.mem_map_of_mem m) t.wall
      (List.mem_map_of_mem n) hs ht)
  · intro h θ w m v n
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp n
    exact fun hs ht => (s.ray_eq t).mpr (h s ms t mt θ hs ht)

private theorem cons :
    Compatible ((p :: ps).map Panel.wall) ↔
      (∀ t ∈ ps, p.Agrees t) ∧ Compatible (ps.map Panel.wall) := by
  rw [compatible_iff,compatible_iff]
  constructor
  · intro h
    exact ⟨fun _ m => h p (.head _) _ (.tail _ m),
      fun _ m _ n => h _ (.tail _ m) _ (.tail _ n)⟩
  · rintro ⟨first,rest⟩ s m t n θ hs ht
    rcases List.mem_cons.mp m with rfl | ms <;> rcases List.mem_cons.mp n with rfl | mt
    · rfl
    · exact first t mt θ hs ht
    · exact (first s ms θ ht hs).symm
    · exact rest s ms t mt θ hs ht

private theorem pairwise_iff : ps.Pairwise Panel.Agrees ↔ Compatible (ps.map Panel.wall) := by
  induction ps with
  | nil => exact ⟨fun _ _ _ m => (by cases m),fun _ => .nil⟩
  | cons p ps ih => rw [List.pairwise_cons,cons,ih]

private def checkFrom {R : Panel a → Panel a → Prop}
    (pair : ∀ p q, Verdict (Face × Disagreement) (R p q)) (i : Nat) :
    (ps : List (Panel a)) → Verdict Conflict (ps.Pairwise R)
  | [] => .ok .nil
  | p :: ps =>
    let first := (Verdict.each (pair p) ps).mapError
      fun (j,c,e) => Conflict.mk i (i+j+1) c e
    (first.andThen fun _ => checkFrom pair (i+1) ps).adapt List.pairwise_cons.symm

/-- Check each unordered pair once. Failure carries the panel indices,
    a substitution witnessing the overlap and the reason for rejection. -/
def check (xs : Enumeration a) (ps : List (Panel a)) :=
  (checkFrom (R := Panel.Agrees) (fun p q => p.checkPair q xs) 0 ps).adapt pairwise_iff

theorem check_iff (xs : Enumeration a) (ps : List (Panel a)) :
    (check xs ps).isOk ↔ Compatible (ps.map Panel.wall) := Verdict.correct _

theorem check_two (xs : Enumeration a) (p q : Panel a) :
    (check xs [p,q]).isOk ↔ (p.guard.meet q.guard).faces = [] ∨ p.leg = q.leg := by
  rw [check_iff,cons,cons,← Panel.agrees_iff]
  simp [Compatible]

def assemble (xs : Enumeration a) (ps : List (Panel a)) : Except Conflict (Tube a) :=
  match check xs ps with
  | .ok h => .ok ⟨ps,h⟩
  | .error e _ => .error e

theorem assemble_iff (xs : Enumeration a) (ps : List (Panel a)) :
    (assemble xs ps).isOk ↔ Compatible (ps.map Panel.wall) := by
  rw [← check_iff xs]
  unfold assemble
  cases check xs ps <;> rfl

theorem assemble_eq (xs : Enumeration a) (ps : List (Panel a)) (t : Tube a) :
    assemble xs ps = .ok t ↔ t.panels = ps := by
  unfold assemble
  obtain ⟨qs,h⟩ := t
  cases check xs ps with
  | ok =>
    constructor
    · intro e; cases e; rfl
    · intro e; change qs = ps at e; cases e; rfl
  | error _ n =>
    constructor
    · intro e; cases e
    · intro e; change qs = ps at e; cases e; exact (n h).elim

def Converts (u : Probe a) (ps : List (Panel a)) :=
  ps.Pairwise (fun p q => p.Converts q u)

theorem compatible (u : Probe a) (h : Converts u ps) : Compatible (ps.map Panel.wall) :=
  pairwise_iff.mp (h.imp fun {_ _} v => Panel.agrees_of_converts _ _ _ v)

def checkOpen (u : Probe a) (ps : List (Panel a)) : Verdict Conflict (Converts u ps) :=
  checkFrom (R := fun p q => p.Converts q u) (fun p q => p.checkOpen q u) 0 ps

def symbolic (u : Probe a) (ps : List (Panel a)) : Except Conflict (Tube a) :=
  match checkOpen u ps with
  | .ok h => .ok ⟨ps,compatible u h⟩
  | .error e _ => .error e

theorem symbolic_eq (u : Probe a) (ps : List (Panel a)) (t : Tube a) :
    symbolic u ps = .ok t ↔ t.panels = ps ∧ Converts u ps := by
  unfold symbolic
  obtain ⟨qs,h⟩ := t
  cases checkOpen u ps with
  | ok v =>
    constructor
    · intro e; cases e; exact ⟨rfl,v⟩
    · rintro ⟨e,_⟩; change qs = ps at e; cases e; rfl
  | error _ n => exact ⟨fun e => (by cases e),fun v => (n v.2).elim⟩

variable (t : Tube a)

def box : Box (cap a) := ⟨t.panels.map Panel.wall,t.valid⟩

def initial (x : a.Elem) : Element Code.family (cap a) := ⟨fun _ => x, fun _ _ => rfl⟩

def result (x : a.Elem) (θ : Stage) : Code.family.total.Obj :=
  Code.family.point (t.box.hcomp.obj θ) ((t.box.comp (initial x)).val θ)

private def send (x : a.Elem) (r : Ray Code.space a) : Code.family.total.Obj :=
  let l := r.leg Dim.one
  Code.family.point l.tip (l.edge.toFun x)

theorem on_face (x : a.Elem) {θ : Stage} (m : p ∈ t.panels) (h : face p.guard θ) :
    t.result x θ = Code.family.point p.target (p.route.lower.run x) :=
  congrArg (send x) (t.box.on_face (w := p.wall) (List.mem_map_of_mem m) h)

theorem off_face (x : a.Elem) {θ : Stage} (h : ∀ p ∈ t.panels, ¬ face p.guard θ) :
    t.result x θ = Code.family.point a x := by
  apply congrArg (send x) (show t.box.ray θ = Ray.stay Code.space a from ?_)
  apply t.box.off_face
  intro w m
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  exact h s ms

theorem order {u : Tube a} (same : t.panels.Perm u.panels) (x : a.Elem) (θ : Stage) :
    t.result x θ = u.result x θ := by
  by_cases h : t.panels.any (fun s => face s.guard θ)
  · obtain ⟨p,m,hp⟩ := List.any_eq_true.mp h
    rw [t.on_face x m hp,u.on_face x (same.mem_iff.mp m) hp]
  · have off : ∀ p ∈ t.panels, ¬ face p.guard θ :=
      fun p m k => h (List.any_eq_true.mpr ⟨p,m,k⟩)
    rw [t.off_face x off,u.off_face x (fun p m => off p (same.mem_iff.mpr m))]

private theorem panels_restrict (θ : Stage) :
    (t.panels.map (fun p => p.restrictTo θ)).map Panel.wall =
      (t.box.reindex (restrict θ)).walls := by
  simp only [Box.reindex, box, List.map_map, Function.comp_def, Panel.wall_restrict]
  rfl

def restrictTo (θ : Stage) : Tube a where
  panels := t.panels.map fun p => p.restrictTo θ
  valid := by rw [t.panels_restrict]; exact (t.box.reindex (restrict θ)).agree

theorem box_restrict (θ : Stage) :
    (t.restrictTo θ).box = t.box.reindex (restrict θ) := by
  have eq : ∀ b c : Box (cap a), b.walls = c.walls → b = c := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    cases h; rfl
  exact eq _ _ (t.panels_restrict θ)

theorem result_restrict (x : a.Elem) (θ η : Stage) :
    (t.restrictTo θ).result x η = t.result x (restrict θ η) := by
  have e : (t.restrictTo θ).box.ray η = t.box.ray (restrict θ η) := by
    rw [t.box_restrict]
    exact t.box.ray_reindex _ _
  exact congrArg (send x) e

/-- Return the target code together with a checked normal value in it. -/
def run (θ : Stage) (input : Tm) : Result Code.family.total.Obj :=
  (fun x => t.result x θ) <$> a.read input

theorem run_eq (θ : Stage) {input : Tm} {r : Code.family.total.Obj} :
    t.run θ input = .ok r ↔
      ∃ x : a.Elem, (HasType [] input a.ty ∧ Conv input x.val) ∧ t.result x θ = r := by
  unfold run
  simp only [← a.read_eq]
  cases a.read input with
  | error => simp [Functor.map, Except.map]
  | ok x => simp [Functor.map, Except.map]

end Tube
end Jihoo.Kan
