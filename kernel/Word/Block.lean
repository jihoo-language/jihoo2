import Word.Circuit

/-! Relate an entire block of core triples to three packed words. -/
namespace Jihoo.Word.Circuit
open Kan

/-- Represent a whole machine-word input as a balanced product of
    triples in the core, one triple at each bit position. -/
def block (n : Nat) (v : Triple (BitVec (2^n))) : (tripleCode.block n).Elem :=
  Code.form n fun i => (v.atBit i.val i.isLt).encode

theorem transport_block (p : Loop) (n : Nat) (v : Triple (BitVec (2^n))) :
    Code.family.transport (p.block n).path (block n v) =
      block n (words (compile p) v) := by
  rw [Route.transport,block,block,Route.run_block]
  apply congrArg (Code.form n)
  funext i
  rw [bit_word,p.transport]
  rfl

theorem transport64 (p : Loop) (v : Triple (BitVec 64)) :
    Code.family.transport (p.block 6).path (block 6 v) = block 6 (words (compile p) v) :=
  transport_block p 6 v

private def fromBits {w : Nat} (f : Fin w → Bool) : BitVec w :=
  BitVec.cast (List.length_ofFn (f := f)) (BitVec.ofBoolListLE (List.ofFn f))

private theorem fromBits_at {w : Nat} (f : Fin w → Bool) (i : Nat) (h : i < w) :
    (fromBits f)[i] = f ⟨i,h⟩ := by
  rw [← BitVec.getLsbD_eq_getElem,fromBits,BitVec.getLsbD_cast,
    BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left h]
  rfl

def unpack (n : Nat) (x : (tripleCode.block n).Elem) : Triple (BitVec (2^n)) :=
  let bits := fun i => Triple.decode (Code.lookup n x i)
  ⟨fromBits (fun i => (bits i).x),fromBits (fun i => (bits i).y),
    fromBits (fun i => (bits i).z)⟩

theorem unpack_at (n : Nat) (x : (tripleCode.block n).Elem) (i : Nat) (h : i < 2^n) :
    ((unpack n x).atBit i h).encode = Code.lookup n x ⟨i,h⟩ := by
  simp only [Triple.atBit,unpack,fromBits_at]
  exact Triple.encode_decode _

theorem unpack_block (n : Nat) (v : Triple (BitVec (2^n))) : unpack n (block n v) = v := by
  apply Triple.ext_bits
  intro i h
  rw [unpack_at,block,Code.lookup_form]

theorem block_unpack (n : Nat) (x : (tripleCode.block n).Elem) :
    block n (unpack n x) = x := by
  unfold block
  simp only [unpack_at]
  exact Code.form_lookup n x

def blockIso (n : Nat) : Iso (Triple (BitVec (2^n))) (tripleCode.block n).Elem :=
  ⟨block n,unpack n,unpack_block n,block_unpack n⟩

/-- Both the forward and reverse circuits act on every typed block. -/
theorem run_packed (p : Loop) (n : Nat) (x : (tripleCode.block n).Elem) :
    unpack n ((p.block n).lower.run x) = words (compile p) (unpack n x) := by
  have h := transport_block p n (unpack n x)
  rw [Route.transport,block_unpack] at h
  rw [h,unpack_block]

end Jihoo.Word.Circuit
