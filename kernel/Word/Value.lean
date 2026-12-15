import Word.Boolean

namespace Jihoo.Word
open Kan

def bitCode : Code := ⟨bit, 1, (check_iff _ _).mp (by cbv), rfl⟩

def boolVal (b : Bool) : bitCode.Elem := ⟨lit b, typed b, normal b⟩

theorem bool_cases (x : bitCode.Elem) :
    x = boolVal false ∨ x = boolVal true := by
  rcases canonical x.property.1 x.property.2 with h | h
  · exact .inr (Subtype.ext h)
  · exact .inl (Subtype.ext h)

def boolIso : Iso Bool bitCode.Elem where
  toFun := boolVal
  invFun x := decide (x.val = yes)
  left b := by cases b <;> rfl
  right x := by rcases bool_cases x with rfl | rfl <;> rfl

def boolDecoder : Decoder bitCode where
  decode v :=
    if v = yes.erase then some (boolVal true)
    else if v = no.erase then some (boolVal false)
    else none
  left x := by rcases bool_cases x with rfl | rfl <;> rfl

-- Present a bit as a function of its two alternatives. For example,
-- applying flip twice to this open argument recovers its normal form.
private def expose := Tm.lam bit (.lam (.univ 0) (.lam (.var 0) (.lam (.var 1)
    (.app (.app (.app (.var 3) (.var 2)) (.var 1)) (.var 0)))))

private def exposeBit : Program bitCode bitCode :=
  .ofTyped (t := expose) ((check_iff _ _).mp (by cbv))

def bitProbe : Probe bitCode := .ofIdentity exposeBit (by
  intro x
  apply exposeBit.run_eq
  rcases bool_cases x with rfl | rfl
  · exact (evaluate_eq.mp (show (evaluate bit (.app expose no)).map Subtype.val =
      .ok no by cbv)).2.1
  · exact (evaluate_eq.mp (show (evaluate bit (.app expose yes)).map Subtype.val =
      .ok yes by cbv)).2.1)

private def bitSplit : Splitter bitCode where
  set _ b _ := (boolVal b).val
  inst _ b _ u := (boolVal b).property.1.inst_closed u
  covers _ x := ⟨boolIso.invFun x,fun _ _ => by
    change Conv (boolIso.toFun _).val x.val
    rw [boolIso.right]⟩
  sample f := boolVal (f [])

def bits : Enumeration bitCode where
  rows _ := [boolVal false, boolVal true]
  covers x := by simpa using bool_cases x
  decoder := some boolDecoder
  table := Table.bool.reindex boolIso.symm
  rowHint := 2
  probe := bitProbe
  splitter := some bitSplit

end Jihoo.Word
