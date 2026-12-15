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

def bits : Enumeration bitCode where
  rows _ := [boolVal false, boolVal true]
  covers x := by simpa using bool_cases x
  decoder := some boolDecoder
  table := Table.bool.reindex boolIso.symm

end Jihoo.Word
