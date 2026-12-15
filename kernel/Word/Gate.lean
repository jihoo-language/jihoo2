/-! A straight-line bitwise target. Each bit of a word computes an
    independent instance of the Boolean operation. -/
namespace Jihoo.Word

inductive Gate where
  | x | y | z | zero | ones
  | and (a b : Gate)
  | or (a b : Gate)
  | xor (a b : Gate)
  deriving Repr, DecidableEq

namespace Gate

def bitAt (a b c : Bool) : Gate → Bool
  | .x => a
  | .y => b
  | .z => c
  | .zero => false
  | .ones => true
  | .and l r => l.bitAt a b c && r.bitAt a b c
  | .or l r => l.bitAt a b c || r.bitAt a b c
  | .xor l r => l.bitAt a b c ^^ r.bitAt a b c

def word {w : Nat} (a b c : BitVec w) : Gate → BitVec w
  | .x => a
  | .y => b
  | .z => c
  | .zero => 0#w
  | .ones => BitVec.allOnes w
  | .and l r => l.word a b c &&& r.word a b c
  | .or l r => l.word a b c ||| r.word a b c
  | .xor l r => l.word a b c ^^^ r.word a b c

-- Keep the proof independent of classical choice.
private theorem ones_bit {w i : Nat} (hi : i < w) : (BitVec.allOnes w)[i] = true := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_allOnes]
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    rw [Nat.pow_succ]
    have pos := Nat.two_pow_pos w
    cases i with
    | zero => rw [Nat.testBit_zero, decide_eq_true_eq]; omega
    | succ i =>
      rw [Nat.testBit_succ, show (2^w * 2 - 1) / 2 = 2^w - 1 by omega]
      exact ih (by omega)

theorem bit_word (g : Gate) {w : Nat} (a b c : BitVec w) (i : Nat) (hi : i < w) :
    (g.word a b c)[i] = g.bitAt a[i] b[i] c[i] := by
  induction g <;> simp only [bitAt, word, BitVec.getElem_and, BitVec.getElem_or,
    BitVec.getElem_xor, BitVec.getElem_zero, ones_bit, *]

/-- Encode all eight assignments in the bit positions of one byte. -/
def mask (g : Gate) : BitVec 8 := g.word 0xf0#8 0xcc#8 0xaa#8

theorem mask_complete {g h : Gate} (e : g.mask = h.mask) (a b c : Bool) :
    g.bitAt a b c = h.bitAt a b c := by
  have atBit (i : Nat) (hi : i < 8) := congrArg (fun n : BitVec 8 => n[i]) e
  simp only [mask, bit_word] at atBit
  cases a <;> cases b <;> cases c
  · simpa using atBit 0 (by decide)
  · simpa using atBit 1 (by decide)
  · simpa using atBit 2 (by decide)
  · simpa using atBit 3 (by decide)
  · simpa using atBit 4 (by decide)
  · simpa using atBit 5 (by decide)
  · simpa using atBit 6 (by decide)
  · simpa using atBit 7 (by decide)

/-- A direct decision tree exists for every three-input truth table. -/
private def select (s h l : Gate) := xor l (and s (xor h l))

private theorem select_bit (s h l : Gate) (a b c : Bool) :
    (select s h l).bitAt a b c = if s.bitAt a b c then h.bitAt a b c else l.bitAt a b c := by
  simp only [select, bitAt]
  cases s.bitAt a b c <;> cases h.bitAt a b c <;> cases l.bitAt a b c <;> rfl

abbrev Truth := Bool → Bool → Bool → Bool

private def expand (f : Truth) : Gate :=
  let leaf := fun i j k => if f i j k then ones else zero
  let last := fun i j => select z (leaf i j true) (leaf i j false)
  let middle := fun i => select y (last i true) (last i false)
  select x (middle true) (middle false)

private theorem expand_bit (f : Truth) (a b c : Bool) : (expand f).bitAt a b c = f a b c := by
  simp only [expand, select_bit, bitAt]
  cases a <;> cases b <;> cases c <;> simp [apply_ite (bitAt _ _ _), bitAt]

-- Search by expression size. No part of the correctness proof depends
-- on finding an optimum, having a total table or trusting the search.
-- Keep the search opaque to definitional equality during proof checking.
private opaque catalogue : Array (Option Gate) := Id.run do
  let leaves := [x, y, z, zero, ones]
  let mut table := Array.replicate 256 none
  let mut levels := #[leaves]
  for g in leaves do
    table := table.setIfInBounds g.mask.toNat (some g)
  let mut count := leaves.length
  for size in [1:8] do
    let mut level := []
    for i in [0:(size+1)/2] do
      for a in levels.getD i [] do
        for b in levels.getD (size-1-i) [] do
          for g in [and a b, or a b, xor a b] do
            let key := g.mask.toNat
            if (table.getD key none).isNone then
              table := table.setIfInBounds key (some g)
              level := g :: level
              count := count+1
              if count = 256 then return table
    levels := levels.push level
  return table

/-- Recheck the selected expression against the source table. -/
def synthesize (f : Truth) : { g : Gate // ∀ a b c, g.bitAt a b c = f a b c } :=
  let full := expand f
  let small := (catalogue.getD full.mask.toNat none).getD full
  if e : small.mask = full.mask then
    ⟨small, fun a b c => (mask_complete e a b c).trans (expand_bit _ _ _ _)⟩
  else ⟨full, expand_bit _⟩

end Gate
end Jihoo.Word
