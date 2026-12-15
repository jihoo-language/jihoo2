import Word.Value
import Word.Gate

/-! Compile a reversible transformation of three bits to three bitwise
    expressions. All outputs share the eight calls to the program. -/
namespace Jihoo.Word
open Kan

structure Triple (α : Type) where
  x : α
  y : α
  z : α
  deriving DecidableEq, Repr

def tripleCode := bitCode.prod (bitCode.prod bitCode)
def triples : Enumeration tripleCode := bits.prod (bits.prod bits)
def tripleDecoder : Decoder tripleCode := boolDecoder.prod (boolDecoder.prod boolDecoder)

namespace Triple

def encode (v : Triple Bool) : tripleCode.Elem :=
  Code.pack (boolVal v.x) (Code.pack (boolVal v.y) (boolVal v.z))

def decode (v : tripleCode.Elem) : Triple Bool :=
  let (x, yz) := Code.unpack v
  let (y, z) := Code.unpack yz
  ⟨boolIso.invFun x, boolIso.invFun y, boolIso.invFun z⟩

@[simp] theorem decode_encode (v : Triple Bool) : decode v.encode = v := by
  change Triple.mk (boolIso.invFun (boolIso.toFun v.x)) (boolIso.invFun (boolIso.toFun v.y))
    (boolIso.invFun (boolIso.toFun v.z)) = v
  rw [boolIso.left, boolIso.left, boolIso.left]

@[simp] theorem encode_decode (v : tripleCode.Elem) : (decode v).encode = v := by
  obtain ⟨x,yz,rfl⟩ := Code.surj v
  obtain ⟨y,z,rfl⟩ := Code.surj yz
  change Code.pack (boolIso.toFun (boolIso.invFun x))
    (Code.pack (boolIso.toFun (boolIso.invFun y)) (boolIso.toFun (boolIso.invFun z))) = _
  rw [boolIso.right, boolIso.right, boolIso.right]

theorem encode_inj {u v : Triple Bool} (h : u.encode = v.encode) : u = v := by
  simpa only [decode_encode] using congrArg decode h

variable {w : Nat}

def atBit (v : Triple (BitVec w)) (i : Nat) (hi : i < w) : Triple Bool :=
  ⟨v.x[i], v.y[i], v.z[i]⟩

theorem ext_bits {u v : Triple (BitVec w)}
    (h : ∀ i hi, (u.atBit i hi).encode = (v.atBit i hi).encode) : u = v := by
  have same i hi := Triple.mk.inj (encode_inj (h i hi))
  have x : u.x = v.x := BitVec.eq_of_getElem_eq fun i hi => (same i hi).1
  have y : u.y = v.y := BitVec.eq_of_getElem_eq fun i hi => (same i hi).2.1
  have z : u.z = v.z := BitVec.eq_of_getElem_eq fun i hi => (same i hi).2.2
  cases u; cases v
  exact Triple.mk.injEq .. |>.mpr ⟨x,y,z⟩

end Triple

abbrev Loop := Route tripleCode tripleCode
abbrev Circuit := Triple Gate

namespace Circuit

private def tabulate {α : Type} (f : Bool → α) : Bool → α :=
  let lo := f false
  let hi := f true
  fun b => if b then hi else lo

private theorem tabulate_eq {α : Type} (f : Bool → α) : tabulate f = f := by
  funext b; cases b <;> rfl

private def realize (f : Gate.Truth) := (Gate.synthesize f).val

private theorem realize_eq (f : Gate.Truth) (x y z : Bool) :
    (realize f).bitAt x y z = f x y z := (Gate.synthesize f).property x y z

private def synthesize (f : Triple Bool → Triple Bool) : Circuit :=
  let table := tabulate fun x => tabulate fun y => tabulate fun z => f ⟨x,y,z⟩
  let gate := fun (get : Triple Bool → Bool) =>
    realize fun x y z => get (table x y z)
  ⟨gate Triple.x, gate Triple.y, gate Triple.z⟩

def eval (g : Circuit) (v : Triple Bool) : Triple Bool :=
  ⟨g.x.bitAt v.x v.y v.z, g.y.bitAt v.x v.y v.z, g.z.bitAt v.x v.y v.z⟩

private theorem synthesize_eq (f : Triple Bool → Triple Bool) (v : Triple Bool) :
    eval (synthesize f) v = f v := by
  simp only [eval, synthesize, tabulate_eq, realize_eq]

def compile (p : Loop) : Circuit :=
  let run := tripleDecoder.run p.lower
  synthesize fun v => Triple.decode (run v.encode)

theorem correct (p : Loop) (v : Triple Bool) :
    (eval (compile p) v).encode = Code.family.transport p.path v.encode := by
  simp only [compile, synthesize_eq, Decoder.run_eq, Triple.encode_decode, p.transport]

variable {w : Nat}

def words (g : Circuit) (v : Triple (BitVec w)) : Triple (BitVec w) :=
  ⟨g.x.word v.x v.y v.z, g.y.word v.x v.y v.z, g.z.word v.x v.y v.z⟩

theorem bit_word (p : Loop) (v : Triple (BitVec w)) (i : Nat) (hi : i < w) :
    ((words (compile p) v).atBit i hi).encode =
      Code.family.transport p.path (v.atBit i hi).encode := by
  rw [← correct]
  simp only [Triple.atBit, words, Gate.bit_word, eval]

theorem same_code (p q : Loop) : compile p = compile q ↔ p.path.Homotopic q.path := by
  rw [p.homotopic_iff q]
  constructor
  · intro e x
    have h := correct p (Triple.decode x)
    rw [e, correct, Triple.encode_decode, p.transport, q.transport] at h
    exact h.symm
  · intro e
    unfold compile
    apply congrArg synthesize
    funext v
    simp only [Decoder.run_eq,e]

/-- Fusing a composite into three expressions preserves every bit. -/
theorem compose (p q : Loop) (v : Triple (BitVec w)) :
    words (compile (p.trans q)) v = words (compile q) (words (compile p) v) := by
  apply Triple.ext_bits
  intro i hi
  rw [bit_word,bit_word,bit_word]
  exact Code.family.transport_trans p.path q.path _

theorem left (p : Loop) (v : Triple (BitVec w)) :
    words (compile p.reverse) (words (compile p) v) = v := by
  apply Triple.ext_bits
  intro i hi
  rw [bit_word,bit_word,p.reverse.transport,p.transport]
  exact p.code.left _

theorem right (p : Loop) (v : Triple (BitVec w)) :
    words (compile p) (words (compile p.reverse) v) = v := by
  apply Triple.ext_bits
  intro i hi
  rw [bit_word,bit_word,p.reverse.transport,p.transport]
  exact p.code.right _

/-- The native expression target and the ordinary erased evaluator
    agree for each input bit, even when the input term needs reduction. -/
theorem execute_bit (p : Loop) (v : Triple (BitVec w)) (i : Nat) (hi : i < w)
    {t : Tm} (h : tripleCode.read t = .ok (v.atBit i hi).encode) :
    execute tripleCode.ty (.app p.lower.term t) =
      .ok ((words (compile p) v).atBit i hi).encode.val.erase := by
  rw [bit_word]
  exact p.execute_transport h

end Circuit
end Jihoo.Word
