import Kernel.Kan.Probe

/-! Case analysis on a single input coordinate. A successful comparison
    must cover every input. An unsuccessful comparison can suggest a
    concrete input to test, but cannot refute a judgment by itself. -/
namespace Jihoo.Kan
open Tm

/-- A path of projections from the input. False selects the first
    field and true selects the second. -/
abbrev Field := List Bool

structure Splitter (a : Code) where
  set : Field → Bool → Tm → Tm
  inst : ∀ k b t u, (set k b t).inst u = set k b (t.inst u)
  covers : ∀ k (x : a.Elem), ∃ b, ∀ t, Conv t x.val → Conv (set k b t) x.val
  sample : (Field → Bool) → a.Elem

inductive Attempt (P : Prop) where
  | proved (h : P)
  | pending (choices : List (Field × Bool))

def Attempt.map {P Q : Prop} (f : P → Q) : Attempt P → Attempt Q
  | .proved h => .proved (f h)
  | .pending ks => .pending ks

namespace Splitter
variable {a : Code}

/-- Agreement after instantiating the one free variable. The two
    expressions may be neutral on an open input. -/
def Agree (a : Code) (t u : Tm) :=
  ∀ x : a.Elem, Conv (t.inst x.val) (u.inst x.val)

-- Replace variable zero while preserving the indices of other variables.
private def replace (v : Tm) : Nat → Tm
  | 0 => v
  | i+1 => var (i+1)

private def specialize (t v : Tm) := (t.subst (replace v)).fuse

private theorem specialize_inst {v x : Tm} (t : Tm) (h : Conv (v.inst x) x) :
    Conv ((specialize t v).inst x) (t.inst x) := by
  apply (((t.subst (replace v)).fuse_steps.conv.symm).inst (.refl x)).trans
  have e : subst (single x) ∘ replace v = single (v.inst x) := by
    funext i; cases i <;> rfl
  rw [Tm.inst,subst_subst,e]
  exact (Conv.refl t).inst h

private theorem combine (s : Splitter a) (k : Field) (t u : Tm)
    (h : ∀ b, Agree a (specialize t (s.set k b (var 0))) (specialize u (s.set k b (var 0)))) :
    Agree a t u := by
  intro x
  obtain ⟨b,r⟩ := s.covers k x
  have e : Conv ((s.set k b (var 0)).inst x.val) x.val := by
    rw [s.inst]
    exact r _ (.refl _)
  exact (specialize_inst t e).symm.trans ((h b x).trans (specialize_inst u e))

private theorem pair_agree {t u v w : Tm} (b : Tm) (h : Agree a t u) (k : Agree a v w) :
    Agree a (pair t v b) (pair u w b) := by
  intro x
  let c := b.subst (up (single x.val))
  exact ((h x).map (fun z => pair z (v.inst x.val) c) (fun p => .pair p (.refl _) (.refl _))).trans
    ((k x).map (fun z => pair (u.inst x.val) z c) (fun p => .pair (.refl _) p (.refl _)))

-- Read the head of an open conditional under its ordinary binders.
private def headField (i : Nat) (path : Field) : Tm → Option Field
  | .var j => if i = j then some path else none
  | .fst t => headField i (false :: path) t
  | .snd t => headField i (true :: path) t
  | .app t _ | .dapp t _ => headField i path t
  | _ => none

private def choose (i : Nat) : Tm → Option Field
  | .lam _ t => choose (i+1) t
  | .dlam t => choose i t
  | t => headField i [] t

-- Prove the output fields independently so that decisions in one
-- field never duplicate the proof of another.
private def fields (leaf : ∀ t u, Attempt (Agree a t u)) :
    ∀ t u, Attempt (Agree a t u)
  | .pair x y b, .pair v w c =>
    if e : b = c then
      match fields leaf x v with
      | .pending ks => .pending ks
      | .proved h => (fields leaf y w).map fun k => by rw [← e]; exact pair_agree b h k
    else .pending []
  | t, u =>
    if e : t = u then .proved (by subst u; exact fun _ => .refl _)
    else leaf t u

def search (s : Splitter a) : Nat → ∀ t u, Attempt (Agree a t u)
  | 0 => fields (fun _ _ => .pending [])
  | n+1 => fields fun t u =>
    match choose 0 t <|> choose 0 u with
    | none => .pending []
    | some k =>
      let branch := fun b => s.search n (specialize t (s.set k b (var 0)))
        (specialize u (s.set k b (var 0)))
      match branch false with
      | .pending ks => .pending ((k,false) :: ks)
      | .proved h =>
        match branch true with
        | .pending ks => .pending ((k,true) :: ks)
        | .proved j => .proved (s.combine k t u (by rintro (_|_); exact h; exact j))

/-- Use the same normal forms for conversion and for case analysis.
    The depth bound limits speculative work at each output. -/
def compare {t u : Tm} (s : Option (Splitter a)) (x : NormalForm t) (y : NormalForm u) :
    Attempt (Agree a t u) :=
  let attempt : Attempt (Agree a x.val y.val) :=
    if h : x.val = y.val then .proved (fun _ => by rw [h])
    else match s with
    | some c => c.search 4 x.val y.val
    | none => .pending []
  attempt.map fun h z =>
    (x.property.1.conv.inst (.refl z.val)).trans
      ((h z).trans (y.property.1.conv.symm.inst (.refl z.val)))

end Splitter

namespace Probe
variable {a b : Code} (s : Probe a)

def compareFinite (c : Option (Splitter a)) (p q : Program a b) :
    Attempt (∀ x, p.run x = q.run x) :=
  (Splitter.compare c (s.result p) (s.result q)).map fun h x => s.same_at p q x (h x)

def testFinite (c : Option (Splitter a)) (p : Program a b) (q : Program b a) :
    Attempt (∀ x, q.run (p.run x) = x) :=
  let wf := WellFormed.cons .nil a.typed
  let l := normalize _ ((q.under (p.under s.type)).normalizes wf)
  let r := normalize _ (s.type.normalizes wf)
  (Splitter.compare c l r).map fun h x => s.restores_at p q x (h x)

end Probe
end Jihoo.Kan
