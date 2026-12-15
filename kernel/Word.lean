import Word.Block
import Word.Toggle
import Word.PathTube
import Word.PathShare

/-! A verified specialization pass from a closed, three-argument Boolean
    function to a bitwise expression. Only checking and the eight calls to
    the erased evaluator take place in the kernel. -/
namespace Jihoo.Word

variable {f : Tm} {g : Gate}

def truth (f : Tm) (h : HasType [] f ternary) : Gate.Truth :=
  fun x y z => (read (apply3 f x y z) (apply3_typed h x y z)).val

def compile (f : Tm) : Result Gate := do
  let ⟨_, _, h⟩ ← check ternary f
  return (Gate.synthesize (truth f h)).val

theorem compile_iff (f : Tm) : (compile f).isOk ↔ HasType [] f ternary := by
  rw [← check_iff]
  unfold compile
  cases check ternary f with
  | error => rfl
  | ok v => cases v; rfl

theorem compile_eq (h : HasType [] f ternary) :
    compile f = .ok (Gate.synthesize (truth f h)).val := by
  unfold compile
  have ok := check_complete h
  cases e : check ternary f with
  | error => rw [e] at ok; contradiction
  | ok v => cases v; rfl

theorem compile_correct (ok : compile f = .ok g) (x y z : Bool) :
    Steps (apply3 f x y z) (lit (g.bitAt x y z)) := by
  have h := (compile_iff f).mp (by rw [ok]; rfl)
  rw [compile_eq h] at ok
  cases ok
  rw [(Gate.synthesize (truth f h)).property]
  exact (read _ (apply3_typed h x y z)).property

/-- Every bit of the word-level result is the normal Boolean computed by
    the original program on the corresponding three input bits. -/
theorem compile_word (ok : compile f = .ok g) {w : Nat} (a b c : BitVec w) (i : Nat) (hi : i < w) :
    Steps (apply3 f a[i] b[i] c[i]) (lit ((g.word a b c)[i])) := by
  rw [Gate.bit_word]
  exact compile_correct ok _ _ _

private theorem same_truth {q : Tm} (hf : HasType [] f ternary)
    (hq : HasType [] q ternary) (e : Conv f.erase.embed q.erase.embed) :
    truth f hf = truth q hq := by
  funext x y z
  have apps : Conv (apply3 f x y z).erase.embed (apply3 q x y z).erase.embed :=
    e.map (fun p => .app (.app (.app p (lit x).erase.embed) (lit y).erase.embed)
      (lit z).erase.embed) fun h => .app (.app (.app h (.refl _)) (.refl _)) (.refl _)
  have left : Steps (apply3 f x y z) (lit (truth f hf x y z)) :=
    (read _ (apply3_typed hf x y z)).property
  have right : Steps (apply3 q x y z) (lit (truth q hq x y z)) :=
    (read _ (apply3_typed hq x y z)).property
  have c := left.erase.conv.symm.trans (apps.trans right.erase.conv)
  have eq := c.normal ((typed _).erase_normal (normal _)) ((typed _).erase_normal (normal _))
  cases ha : truth f hf x y z <;> cases hb : truth q hq x y z <;>
    rw [ha, hb] at eq <;> first | rfl | cases eq

/-- A checked path between two programs is a certificate that the same
    expression will be emitted for both endpoints. -/
theorem compile_path {x y p : Tm} (h : HasPath [] ternary.dwk x y p) :
    compile x = compile y := by
  have hx : HasType [] x ternary := by simpa using h.left.1
  have hy : HasType [] y ternary := by simpa using h.right.1
  rw [compile_eq hx, compile_eq hy, same_truth hx hy h.erase]

end Jihoo.Word
