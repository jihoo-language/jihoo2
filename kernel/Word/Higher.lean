import Kernel.Higher
import Word.Circuit

/-! Specialize a closed universe loop on three bits. A successful
specialization justifies the observable reduction on each bit of
each output word and checks that the two circuits are inverses. -/
namespace Jihoo.Higher.Bits
open Jihoo.Word (Triple Circuit)
abbrev Input := Triple Bool

def shape : Shape := [⟨[]⟩,⟨[]⟩]
def type (i : Nat) : Term := .sigma (.hit i) (.sigma (.hit i) (.hit i))
def loop (i : Nat) := Term.eq (.univ 0) (type i) (type i)

def bit (i : Nat) (b : Bool) : Term := .cell i ⟨b.toNat,[]⟩
def encode (i : Nat) (v : Input) : Term := .pair (bit i v.x) (.pair (bit i v.y) (bit i v.z))

def transport (i : Nat) (p : Term) (rev : Bool) (v : Input) : Term :=
  let r := if rev then (Dim.var 0).rev else Dim.var 0
  let body := Term.atp (Term.ann (loop i) p).dwk r (type i) (type i)
  .coe body .zero (encode i v)

def inputs : List Input := [false,true].flatMap fun x =>
  [false,true].flatMap fun y => [false,true].map fun z => ⟨x,y,z⟩

private theorem complete (v : Input) : v ∈ inputs := by
  rcases v with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

/-- Require concrete forward reductions of all three projections.
A neutral result, a path proof or failure to find a counterexample
cannot stand in for a computed output. -/
structure Observed (W : World) (i : Nat) (t : Term) (v : Input) : Prop where
  typed : Checks W {} t (type i)
  first : Red W (.fst t) (bit i v.x)
  second : Red W (.fst (.snd t)) (bit i v.y)
  third : Red W (.snd (.snd t)) (bit i v.z)

theorem Observed.equal {W : World} {i : Nat} {t : Term} {v : Input}
    (h : Observed W i t v) : Conv W t (encode i v) :=
  .pairEtaR (.heads h.first .refl .refl)
    (.pairEtaR (.heads h.second .refl .refl) (.heads h.third .refl .refl))

private def read (W : World) (i : Nat) (t : Term) (budget : Budget) :
    Result { b // Red W t (bit i b) } := do
  let ⟨v,h⟩ ← head W budget.depth t
  if e : v = bit i false then return ⟨false,e ▸ h⟩
  if e : v = bit i true then return ⟨true,e ▸ h⟩
  throw s!"transport stopped at {v.kind}, expected a bit"

private def observe (T : Theory) (i : Nat) (t : Term) (budget : Budget) :
    Result { v // Observed T.val i t v } := do
  let u ← T.check (type i) t budget
  if e : u.goal.term = type i ∧ u.value = t then
    let x ← read T.val i (.fst t) budget
    let y ← read T.val i (.fst (.snd t)) budget
    let z ← read T.val i (.snd (.snd t)) budget
    return ⟨⟨x.val,y.val,z.val⟩, e.2 ▸ e.1 ▸ u.proof, x.property,y.property,z.property⟩
  throw "transport changed on rechecking"

private def both {P : Bool → Type} (f : (b : Bool) → Result (P b)) :
    Result ((b : Bool) → P b) := do
  let a ← f false
  let b ← f true
  return fun x => match x with | false => a | true => b

private def tabulate {P : Input → Type} (f : (v : Input) → Result (P v)) :
    Result ((v : Input) → P v) := do
  let t ← both (P := fun a => (b c : Bool) → P ⟨a,b,c⟩) fun a =>
    both (P := fun b => (c : Bool) → P ⟨a,b,c⟩) fun b =>
      both (P := fun c => P ⟨a,b,c⟩) fun c => f ⟨a,b,c⟩
  return fun v => t v.x v.y v.z

structure Action (W : World) (i : Nat) (p : Term) (rev : Bool) where
  circuit : Circuit
  correct : ∀ v, Observed W i (transport i p rev v) (Circuit.eval circuit v)

theorem Action.bit {W : World} {i : Nat} {p : Term} {rev : Bool}
    (a : Action W i p rev) {n : Nat} (x : Triple (BitVec n)) (j : Nat) (hj : j < n) :
    Observed W i (transport i p rev (x.atBit j hj)) ((Circuit.words a.circuit x).atBit j hj) := by
  have h := a.correct (x.atBit j hj)
  simpa only [Triple.atBit, Circuit.words, Word.Gate.bit_word, Circuit.eval] using h

private def action (T : Theory) (i : Nat) (p : Term) (rev : Bool) (budget : Budget) :
    Result (Action T.val i p rev) := do
  let rows ← tabulate (P := fun v => { u // Observed T.val i (transport i p rev v) u })
    fun v => context s!"{repr v}" (observe T i (transport i p rev v) budget)
  let f := fun v => (rows v).val
  return ⟨Circuit.synthesize f,fun v => by rw [Circuit.synthesize_eq]; exact (rows v).property⟩

def Cancels (a b : Circuit) (v : Input) := Circuit.eval b (Circuit.eval a v) = v
instance (a b : Circuit) (v : Input) : Decidable (Cancels a b v) := by
  unfold Cancels
  infer_instance

theorem invert {a b : Circuit} (back : ∀ v, Cancels a b v) {n : Nat} (x : Triple (BitVec n)) :
    Circuit.words b (Circuit.words a x) = x := by
  apply Triple.ext_bits
  intro j hj
  have h := congrArg Triple.encode (back (x.atBit j hj))
  simpa only [Triple.atBit, Circuit.words, Word.Gate.bit_word, Circuit.eval] using h

structure Program (W : World) (i : Nat) where
  path : Term
  domain : W.shapes[i]? = some shape
  proof : Checks W {} path (loop i)
  forward : Action W i path false
  backward : Action W i path true
  left : ∀ v, Cancels forward.circuit backward.circuit v
  right : ∀ v, Cancels backward.circuit forward.circuit v

private def cancel (a b : Circuit) : Result (Evidence (∀ v, Cancels a b v)) := do
  if ok : ∀ v ∈ inputs, Cancels a b v then return ⟨(),fun v => ok v (complete v)⟩
  throw "the two tables do not cancel"

def compile (T : Theory) (i : Nat) (q : Term) (budget : Budget := {}) :
    Result (Program T.val i) := do
  if domain : T.val.shapes[i]? = some shape then
    let p ← T.check (loop i) q budget
    if h : p.goal.term = loop i then
      let f ← context "forward" <| action T i p.value false budget
      let b ← context "backward" <| action T i p.value true budget
      let l ← cancel f.circuit b.circuit
      let r ← cancel b.circuit f.circuit
      return ⟨p.value,domain,h ▸ p.proof,f,b,l.property,r.property⟩
    throw "expected a loop on triples"
  throw "expected a data type with exactly two points"

end Jihoo.Higher.Bits
