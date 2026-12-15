/-! Interval expressions in the free De Morgan algebra. A dimension and
    its reversal are independent generators of the underlying distributive
    lattice. In particular, the middle of an interval is observable.

    Ordered binary decision diagrams give structural comparison, including
    after substituting expressions for dimensions. -/
namespace Jihoo

namespace Dim

structure Literal where
  index : Nat
  negative : Bool
  deriving Repr, DecidableEq

def Literal.flip (k : Literal) : Literal := ⟨k.index, !k.negative⟩

@[simp] theorem Literal.flip_flip (k : Literal) : k.flip.flip = k := by
  cases k; simp [flip]

private def Literal.key (k : Literal) := 2 * k.index + k.negative.toNat

private theorem Literal.inj {x y : Literal} (e : x.key = y.key) : x = y := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  cases a <;> cases b <;> simp [key] at * <;> omega

abbrev Env := Literal → Bool

def dual (ρ : Env) : Env := fun k => !ρ k.flip

@[simp] theorem dual_dual (ρ : Env) : dual (dual ρ) = ρ := by
  funext k; simp [dual]

private inductive Tree where
  | leaf (b : Bool)
  | node (k : Literal) (lo hi : Tree)
  deriving Repr, DecidableEq

namespace Tree

private def read : Tree → Env → Bool
  | .leaf b, _ => b
  | .node k l h, ρ => if ρ k then read h ρ else read l ρ

private inductive Valid : Nat → Tree → Prop where
  | leaf {n b} : Valid n (.leaf b)
  | node {n k l h} : n ≤ k.key → Valid (k.key+1) l → Valid (k.key+1) h →
      l ≠ h → (∀ ρ, read l ρ → read h ρ) → Valid n (.node k l h)

variable {m n : Nat} {a b : Tree}

private theorem Valid.weaken (h : Valid n a) (l : m ≤ n) : Valid m a := by
  cases h with
  | leaf => exact .leaf
  | node i lo hi d p => exact .node (Nat.le_trans l i) lo hi d p

private theorem Valid.agree (h : Valid n a) {ρ τ : Env}
    (e : ∀ k, n ≤ k.key → ρ k = τ k) : a.read ρ = a.read τ := by
  induction h with
  | leaf => rfl
  | @node _ k _ _ l _ _ _ _ il ih =>
    have r : ∀ i : Literal, k.key+1 ≤ i.key → ρ i = τ i := fun i _ => e i (by omega)
    simp only [read, e k l, il r, ih r]

private def set (ρ : Env) (k : Literal) (x : Bool) : Env := fun i => if i = k then x else ρ i

private theorem Valid.at_set {k : Literal} (h : Valid (k.key+1) a) (ρ : Env) (x : Bool) :
    a.read (set ρ k x) = a.read ρ := by
  apply h.agree
  intro j hj
  have d : j ≠ k := by intro e; subst j; omega
  simp [set, d]

private theorem split_read {k l h} (lo : Valid (Literal.key k+1) l)
    (hi : Valid (k.key+1) h) (ρ : Env) (x : Bool) :
    read (.node k l h) (set ρ k x) = if x then read h ρ else read l ρ := by
  simp only [read, lo.at_set, hi.at_set, show set ρ k x k = x by simp [set]]

private theorem extTree {n : Nat} {a b : Tree} (ha : Valid n a) (hb : Valid n b) (e : ∀ ρ, a.read ρ = b.read ρ) :
    a = b := by
  cases ha with
  | @leaf _ x =>
    cases hb with
    | leaf => exact congrArg Tree.leaf (e (fun _ => false))
    | @node _ j l h _ lo hi ne _ =>
      apply (ne _).elim
      refine extTree lo hi ?_
      intro ρ
      have z := e (set ρ j false)
      have o := e (set ρ j true)
      rw [split_read lo hi] at z o
      exact z.symm.trans o
  | @node _ i l h ki lo hi ne p =>
    have first (v : Valid (i.key+1) b) : False := by
      apply ne
      refine extTree lo hi ?_
      intro ρ
      have z := e (set ρ i false)
      have o := e (set ρ i true)
      rw [split_read lo hi, v.at_set] at z o
      exact z.trans o.symm
    cases hb with
    | leaf => exact (first .leaf).elim
    | @node _ j l' h' kj lo' hi' ne' p' =>
      if lt : i.key < j.key then exact (first (.node lt lo' hi' ne' p')).elim
      else if gt : j.key < i.key then
        have v : Valid (j.key+1) (.node i l h) := .node gt lo hi ne p
        apply (ne' _).elim
        refine extTree lo' hi' ?_
        intro ρ
        have z := e (set ρ j false)
        have o := e (set ρ j true)
        rw [split_read lo' hi', v.at_set] at z o
        exact z.symm.trans o
      else
        have eq : i = j := Literal.inj (by omega)
        subst j
        have same (ρ : Env) (x : Bool) := e (set ρ i x)
        simp only [split_read lo hi, split_read lo' hi'] at same
        have el : l = l' := extTree lo lo' (fun ρ => same ρ false)
        have eh : h = h' := extTree hi hi' (fun ρ => same ρ true)
        rw [el, eh]
termination_by sizeOf a + sizeOf b
decreasing_by all_goals subst_vars; simp <;> omega

private def branch (k : Literal) (l h : Tree) := if l = h then l else node k l h

private theorem read_branch (k : Literal) (l h : Tree) (ρ : Env) :
    (branch k l h).read ρ = if ρ k then h.read ρ else l.read ρ := by
  unfold branch
  split
  · subst_vars; simp
  · rfl

private theorem valid_branch {k : Literal} (bnd : n ≤ k.key) (lo : Valid (k.key+1) a)
    (hi : Valid (k.key+1) b) (p : ∀ ρ, a.read ρ → b.read ρ) : Valid n (branch k a b) := by
  unfold branch
  split
  · exact lo.weaken (by omega)
  · exact .node bnd lo hi (by assumption) p

-- The absorbing value is false for meet and true for join.
private def op (v x y : Bool) := if x = v then v else y

private theorem monotone {v a b c d : Bool}
    (l : a → b) (r : c → d) : op v a c → op v b d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [op]

private abbrev Computes (n : Nat) (f : Env → Bool) :=
  { t : Tree // Valid n t ∧ ∀ ρ, t.read ρ = f ρ }

private def splitAt {n : Nat} {k : Literal} {low high : Env → Bool} (bound : n ≤ k.key)
    (l : Computes (k.key+1) low) (h : Computes (k.key+1) high) (p : ∀ ρ, low ρ → high ρ) :
    Computes n (fun ρ => if ρ k then high ρ else low ρ) :=
  ⟨branch k l.val h.val, valid_branch bound l.property.1 h.property.1
    (by simp only [l.property.2, h.property.2]; exact p),
    by intro ρ; rw [read_branch, l.property.2, h.property.2]⟩

private theorem Valid.parts {k : Literal} (e : Valid n (.node k a b)) :
    n ≤ k.key ∧ Valid (k.key+1) a ∧ Valid (k.key+1) b ∧ a ≠ b ∧ (∀ ρ, read a ρ → read b ρ) := by
  cases e with | node i l h d p => exact ⟨i, l, h, d, p⟩

private def castResult {f g : Env → Bool} (t : Computes n f) (e : ∀ ρ, f ρ = g ρ) :
    Computes n g := ⟨t.val, t.property.1, fun ρ => (t.property.2 ρ).trans (e ρ)⟩

private def combine (v : Bool) {n : Nat} (a b : Tree) (ha : Valid n a) (hb : Valid n b) :
    Computes n (fun ρ => op v (a.read ρ) (b.read ρ)) :=
  match a, b with
  | .leaf x, t =>
    if h : x = v then ⟨.leaf v, .leaf, by simp [read, op, h]⟩
    else ⟨t, hb, by simp [read, op, h]⟩
  | t, .leaf x =>
    if h : x = v then ⟨.leaf v, .leaf, by simp [read, op, h]⟩
    else ⟨t, ha, by intro ρ; cases v <;> cases x <;> cases et : t.read ρ <;> simp_all [read, op]⟩
  | .node i l h, .node j l' h' => by
    obtain ⟨bi, il, ih, di, pi⟩ := ha.parts
    obtain ⟨bj, jl, jh, dj, pj⟩ := hb.parts
    if lt : i.key < j.key then
      have r := Valid.node lt jl jh dj pj
      let lo := combine v l (.node j l' h') il r
      let hi := combine v h (.node j l' h') ih r
      exact castResult (splitAt bi lo hi (fun ρ => monotone (pi ρ) id))
        (by intro ρ; simp only [read]; split <;> rfl)
    else if gt : j.key < i.key then
      have r := Valid.node gt il ih di pi
      let lo := combine v (.node i l h) l' r jl
      let hi := combine v (.node i l h) h' r jh
      exact castResult (splitAt bj lo hi (fun ρ => monotone id (pj ρ)))
        (by intro ρ; simp only [read]; split <;> rfl)
    else
      have e : i = j := Literal.inj (by omega)
      subst j
      let lo := combine v l l' il jl
      let hi := combine v h h' ih jh
      exact castResult (splitAt bi lo hi (fun ρ => monotone (pi ρ) (pj ρ)))
        (by intro ρ; simp only [read]; split <;> rfl)
termination_by sizeOf a + sizeOf b
decreasing_by all_goals subst_vars; simp <;> omega

end Tree
end Dim

/-- An interval expression with a unique diagram for its meaning. -/
structure Dim where
  private mk ::
  private tree : Dim.Tree
  private valid : Dim.Tree.Valid 0 tree
  deriving DecidableEq

namespace Dim

private def Tree.render : Tree → String
  | .leaf b => if b then "1" else "0"
  | .node k l h =>
    let x := (if k.negative then "~i" else "i") ++ toString k.index
    let top := if h = .leaf true then x else "(" ++ x ++ " ∧ " ++ h.render ++ ")"
    if l = .leaf false then top else "(" ++ l.render ++ " ∨ " ++ top ++ ")"

instance : Repr Dim := ⟨fun d _ => .text d.tree.render⟩

def eval (d : Dim) : Env → Bool := d.tree.read

@[ext] theorem ext {d e : Dim} (h : ∀ ρ, d.eval ρ = e.eval ρ) : d = e := by
  have eq := Tree.extTree d.valid e.valid h
  cases d; cases e
  congr

def endpoint (b : Bool) : Dim := ⟨.leaf b, .leaf⟩
abbrev zero := endpoint false
abbrev one := endpoint true

def atom (l : Literal) : Dim :=
  ⟨.node l (.leaf false) (.leaf true), .node (Nat.zero_le _) .leaf .leaf (by decide)
    (fun _ _ => rfl)⟩

def var (i : Nat) := atom ⟨i, false⟩

private def op (v : Bool) (d e : Dim) : Dim :=
  let c := Tree.combine v d.tree e.tree d.valid e.valid
  ⟨c.val, c.property.1⟩

def meet := op false
def join := op true

variable (ρ : Env) (d e : Dim)

@[simp] theorem eval_endpoint (x : Bool) : (endpoint x).eval ρ = x := rfl

@[simp] theorem eval_atom (k : Literal) : (atom k).eval ρ = ρ k := by
  simp [eval, atom, Tree.read]

@[simp] theorem eval_var (i : Nat) : (var i).eval ρ = ρ ⟨i, false⟩ := eval_atom ρ _

@[simp] theorem eval_meet : (meet d e).eval ρ = (d.eval ρ && e.eval ρ) := by
  refine ((Tree.combine false d.tree e.tree d.valid e.valid).property.2 ρ).trans ?_
  change Tree.op false (d.eval ρ) (e.eval ρ) = _
  cases d.eval ρ <;> rfl

@[simp] theorem eval_join : (join d e).eval ρ = (d.eval ρ || e.eval ρ) := by
  refine ((Tree.combine true d.tree e.tree d.valid e.valid).property.2 ρ).trans ?_
  change Tree.op true (d.eval ρ) (e.eval ρ) = _
  cases d.eval ρ <;> rfl


-- A monotone node with children l ≤ h denotes l ∨ (x ∧ h).
-- Dualizing this polynomial also handles reversal under a substitution.
private def rebuild (inv : Bool) (f : Literal → Dim) : Tree → Dim
  | .leaf x => endpoint (if inv then !x else x)
  | .node k l h =>
    -- Most bound coordinates are single literals. Both dual forms
    -- of the polynomial below reduce to the same substitution in this case.
    if l = .leaf false ∧ h = .leaf true then f k
    else
      let a := rebuild inv f l
      let b := rebuild inv f h
      if inv then meet a (join (f k) b) else join a (meet (f k) b)

private theorem rebuild_node (inv : Bool) (f : Literal → Dim) (k l h) :
    rebuild inv f (.node k l h) =
      let a := rebuild inv f l
      let b := rebuild inv f h
      if inv then meet a (join (f k) b) else join a (meet (f k) b) := by
  rw [rebuild]
  split
  · next e =>
    obtain ⟨rfl,rfl⟩ := e
    ext
    cases inv <;> simp [rebuild]
  · rfl

private theorem eval_rebuild (inv : Bool) (f : Literal → Dim) {a : Tree} {n : Nat}
    (v : Tree.Valid n a) :
    (rebuild inv f a).eval ρ =
      let τ := fun k => (f k).eval ρ
      if inv then !(a.read (fun k => !τ k)) else a.read τ := by
  induction v with
  | leaf => simp [rebuild, Tree.read]
  | @node _ k l h _ _ _ _ mono il ih =>
    let τ := fun i => (f i).eval ρ
    cases inv
    · have p := mono τ
      simp only [rebuild_node, Bool.false_eq_true, ↓reduceIte, eval_join, eval_meet, il, ih, Tree.read]
      change (l.read τ || (τ k && h.read τ)) = if τ k then h.read τ else l.read τ
      cases e : τ k <;> simp
      exact p
    · let τ' := fun i => !τ i
      have p := mono τ'
      simp only [rebuild_node, ↓reduceIte, eval_join, eval_meet, il, ih, Tree.read]
      change ((!l.read τ') && (τ k || !h.read τ')) = !(if !τ k then h.read τ' else l.read τ')
      cases e : τ k <;> cases el : l.read τ' <;> cases eh : h.read τ' <;> simp_all

def rev (d : Dim) := rebuild true (fun k => atom k.flip) d.tree

@[simp] theorem eval_rev : (rev d).eval ρ = !d.eval (dual ρ) := by
  unfold rev
  rw [eval_rebuild ρ _ _ d.valid]
  simp [eval, atom, Tree.read]
  rfl


def mapEnv (σ : Nat → Dim) (ρ : Env) : Env := fun k =>
  if k.negative then !(σ k.index).eval (dual ρ) else (σ k.index).eval ρ

def subst (σ : Nat → Dim) (d : Dim) : Dim :=
  rebuild false (fun k => if k.negative then (σ k.index).rev else σ k.index) d.tree

@[simp] theorem eval_subst (σ : Nat → Dim) : (d.subst σ).eval ρ = d.eval (mapEnv σ ρ) := by
  unfold subst
  rw [eval_rebuild ρ _ _ d.valid]
  change d.tree.read _ = d.tree.read _
  congr 1
  funext k
  cases k with | mk i s => cases s <;> simp [mapEnv]

@[simp] theorem dual_map (σ : Nat → Dim) : dual (mapEnv σ ρ) = mapEnv σ (dual ρ) := by
  funext k
  cases k with | mk i s => cases s <;> simp [dual, mapEnv, Literal.flip]

@[simp] theorem map_var : mapEnv var ρ = ρ := by
  funext k
  cases k with | mk i s => cases s <;> simp [dual, mapEnv, Literal.flip]


@[simp] theorem rev_rev : d.rev.rev = d := by ext; simp

@[simp] theorem rev_endpoint (b : Bool) : (endpoint b).rev = endpoint (!b) := by ext; simp

@[simp] theorem rev_meet : (d.meet e).rev = d.rev.join e.rev := by ext; simp

@[simp] theorem rev_join : (d.join e).rev = d.rev.meet e.rev := by ext; simp

@[simp] theorem meet_zero : d.meet zero = zero := by ext; simp [zero]
@[simp] theorem zero_meet : zero.meet d = zero := by ext; simp [zero]
@[simp] theorem meet_one : d.meet one = d := by ext; simp [one]
@[simp] theorem one_meet : one.meet d = d := by ext; simp [one]
@[simp] theorem meet_self : d.meet d = d := by ext; simp
@[simp] theorem join_zero : d.join zero = d := by ext; simp [zero]
@[simp] theorem zero_join : zero.join d = d := by ext; simp [zero]
@[simp] theorem join_one : d.join one = one := by ext; simp [one]
@[simp] theorem one_join : one.join d = one := by ext; simp [one]
@[simp] theorem join_self : d.join d = d := by ext; simp

theorem meet_comm : d.meet e = e.meet d := by ext; simp [Bool.and_comm]
theorem join_comm : d.join e = e.join d := by ext; simp [Bool.or_comm]

variable (σ τ : Nat → Dim)

@[simp] theorem subst_var (i : Nat) : (var i).subst σ = σ i := by ext; simp [mapEnv]
@[simp] theorem subst_endpoint (b : Bool) : (endpoint b).subst σ = endpoint b := by ext; simp
@[simp] theorem subst_rev : d.rev.subst σ = (d.subst σ).rev := by ext; simp
@[simp] theorem subst_meet : (d.meet e).subst σ = (d.subst σ).meet (e.subst σ) := by ext; simp
@[simp] theorem subst_join : (d.join e).subst σ = (d.subst σ).join (e.subst σ) := by ext; simp
@[simp] theorem subst_id : d.subst var = d := by ext; simp

theorem subst_subst : (d.subst σ).subst τ = d.subst (subst τ ∘ σ) := by
  apply ext
  intro η
  simp only [eval_subst]
  congr 1
  funext k
  cases k with | mk i s => cases s <;> simp [mapEnv]


private def Tree.width : Tree → Nat
  | .leaf _ => 0
  | .node k l h => max (k.index+1) (max l.width h.width)

def width (d : Dim) := d.tree.width

private theorem Tree.agree {ρ τ : Env} {t : Tree} (h : ∀ k : Literal, k.index < t.width → ρ k = τ k) :
    t.read ρ = t.read τ := by
  induction t with
  | leaf => rfl
  | node k _ _ il ih =>
    simp only [Tree.width] at h
    rw [read, read, h k (by omega), il (fun i _ => h i (by omega)), ih (fun i _ => h i (by omega))]

theorem agree {σ τ : Nat → Dim} (h : ∀ i, i < d.width → σ i = τ i) : d.subst σ = d.subst τ := by
  apply ext
  intro η
  rw [eval_subst, eval_subst]
  apply Tree.agree
  intro k l
  simp only [mapEnv, h k.index l]

/-- Substitution under an interval binder. The two index spaces for
    dimensions and ordinary term variables are disjoint. -/
abbrev shift := var ∘ Nat.succ
abbrev wk := subst shift

def up (σ : Nat → Dim) : Nat → Dim
  | 0 => var 0
  | i+1 => (σ i).wk

def cons (x : Dim) (σ : Nat → Dim) : Nat → Dim
  | 0 => x
  | i+1 => σ i

abbrev single (x : Dim) := cons x var

theorem shift_up : subst (up σ) ∘ shift = wk ∘ σ := by
  funext i
  simp [shift, up, wk]

theorem shift_cons (x : Dim) : subst (cons x σ) ∘ shift = σ := by
  funext i
  simp [shift, cons]

@[simp] theorem up_var : up var = var := by
  funext i; cases i <;> simp [up, wk, shift]

theorem up_comp : subst (up τ) ∘ up σ = up (subst τ ∘ σ) := by
  funext i
  cases i with
  | zero => simp [up]
  | succ i =>
    change ((σ i).subst shift).subst (up τ) = ((σ i).subst τ).subst shift
    rw [subst_subst, subst_subst, shift_up]

theorem up_cons (x : Dim) : subst (single x) ∘ up σ = cons x σ := by
  funext i
  cases i <;> simp [up, wk, single, subst_subst, shift_cons, cons]


/-- Reading only interval endpoints cannot distinguish either of these
    expressions from a constant. Independent literals witness the difference. -/
theorem interior (i : Nat) :
    (var i).meet (var i).rev ≠ zero ∧ (var i).join (var i).rev ≠ one := by
  constructor
  · intro h
    have e := congrArg (fun t => eval t (fun _ => true)) h
    simp [dual, zero] at e
  · intro h
    have e := congrArg (fun t => eval t (fun _ => false)) h
    simp [dual, one] at e

theorem meet_join (p : Dim) : d.meet (e.join p) = (d.meet e).join (d.meet p) := by
  ext
  simp [Bool.and_or_distrib_left]


private theorem Tree.monotoneRead {t : Tree} {n : Nat} (v : Tree.Valid n t)
    {ρ τ : Env} (h : ∀ k, ρ k → τ k) : t.read ρ → t.read τ := by
  induction v with
  | leaf => exact id
  | @node _ k _ _ _ _ _ _ mono l r =>
    simp only [Tree.read]
    by_cases hi : ρ k
    · simp only [hi, h k hi, ↓reduceIte]; exact r
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      split
      · exact fun x => mono τ (l x)
      · exact l

theorem eq_one_iff : d = one ↔ d.eval (fun _ => false) := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact ext fun _ => Tree.monotoneRead d.valid (fun _ p => by cases p) h

theorem eq_zero_iff : d = zero ↔ d.eval (fun _ => true) = false := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply ext
    intro η
    exact Bool.eq_false_iff.mpr fun e =>
      Bool.eq_false_iff.mp h (Tree.monotoneRead d.valid (fun _ _ => rfl) e)


-- Extract a disjunction of conjunctions. A high clause that already
-- forces the low branch contributes no new assignments.
private def Tree.clauses : Tree → List (List Literal)
  | .leaf true => [[]]
  | .leaf false => []
  | .node k l h =>
    l.clauses ++ (h.clauses.filter fun c => !l.read (fun j => c.contains j)).map (k :: ·)

private theorem Tree.read_iff {t : Tree} {n : Nat} (v : Tree.Valid n t) :
    t.read ρ ↔ ∃ c ∈ t.clauses, ∀ k ∈ c, ρ k = true := by
  induction v with
  | @leaf _ b => cases b <;> simp [Tree.read, Tree.clauses]
  | @node _ k l h _ lo _ _ mono il ih =>
    constructor
    · intro hr
      by_cases left : l.read ρ
      · obtain ⟨c, mem, force⟩ := il.mp left
        exact ⟨c, List.mem_append_left _ mem, force⟩
      have high : ρ k := by
        by_cases hk : ρ k
        · exact hk
        · simp [Tree.read, hk, left] at hr
      have right : h.read ρ := by simpa [Tree.read, high] using hr
      obtain ⟨c, mem, force⟩ := ih.mp right
      have keep : l.read (fun j => c.contains j) = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        have yes := Tree.monotoneRead lo (τ := ρ) (fun j hj => force j (by simpa using hj)) e
        exact left yes
      refine ⟨k :: c, List.mem_append_right _ (List.mem_map.mpr
        ⟨c, List.mem_filter.mpr ⟨mem, by rw [keep]; rfl⟩, rfl⟩), ?_⟩
      simpa using And.intro high force
    · rintro ⟨c, mem, force⟩
      rcases List.mem_append.mp mem with old | new
      · have left := il.mpr ⟨c, old, force⟩
        simp [Tree.read, left, mono ρ left]
      obtain ⟨d, m, rfl⟩ := List.mem_map.mp new
      have high := force k (by simp)
      have right := ih.mpr ⟨d, (List.mem_filter.mp m).1,
        fun j h => force j (List.mem_cons_of_mem _ h)⟩
      simp [Tree.read, high, right]

def clauses (d : Dim) := d.tree.clauses

theorem eval_iff : d.eval ρ ↔ ∃ c ∈ d.clauses, ∀ k ∈ c, ρ k = true := Tree.read_iff ρ d.valid

/-- Retain the faces which hold with dimension zero still free,
then drop that dimension. Both polarities of its generator disappear.
In particular the union of its endpoints does not cover its interior. -/
def throughout (r : Dim) : Dim :=
  rebuild false (fun k => match k.index with
    | 0 => zero
    | n+1 => atom ⟨n,k.negative⟩) r.tree

private def free (ρ : Env) : Env
  | ⟨0,_⟩ => false
  | ⟨n+1,s⟩ => ρ ⟨n,s⟩

private theorem eval_throughout (r : Dim) : r.throughout.eval ρ = r.eval (free ρ) := by
  unfold throughout
  rw [eval_rebuild ρ _ _ r.valid]
  change r.tree.read _ = r.tree.read _
  congr 1
  funext k
  rcases k with ⟨n,b⟩
  cases n <;> simp [free,zero]

private theorem shift_free : mapEnv shift (free ρ) = ρ := by
  funext k
  rcases k with ⟨n,b⟩
  cases b <;> simp [shift,mapEnv,dual,Literal.flip,free]

private theorem up_free (θ : Nat → Dim) : mapEnv (up θ) (free ρ) = free (mapEnv θ ρ) := by
  funext k
  rcases k with ⟨n,b⟩
  cases n <;> cases b
  · rfl
  · rfl
  · simp [mapEnv,up,free,wk,shift_free]
  · simp only [mapEnv,up,free,ite_true,wk,eval_subst,← dual_map,shift_free]

theorem throughout_subst (r : Dim) (θ : Nat → Dim) :
    (r.subst (up θ)).throughout = r.throughout.subst θ := by
  ext
  simp only [eval_throughout, eval_subst, up_free]

theorem throughout_iff (r : Dim) (θ : Nat → Dim) :
    r.throughout.subst θ = one ↔ r.subst (up θ) = one := by
  rw [← throughout_subst,eq_one_iff,eval_throughout,eq_one_iff]
  have e : free (fun _ => false) = fun _ => false := by
    funext k
    rcases k with ⟨n,b⟩
    cases n <;> rfl
  rw [e]

theorem throughout_join (r s : Dim) :
    (r.join s).throughout = r.throughout.join s.throughout := by
  ext
  simp only [eval_throughout,eval_join]

end Dim
end Jihoo
