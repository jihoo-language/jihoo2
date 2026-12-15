import Word.Value

/-! Toggle a target bit according to a core predicate. The controls
    are untouched. The inverse proof uses Boolean canonicity only at
    the predicate result and the target. The domain can be infinite. -/
namespace Jihoo.Word
open Tm Kan

private def xorTerm :=
  let choose := fun b t f => app (app (app b (var 2)) t) f
  let p := var 3
  let body := choose (fst p) (choose (snd p) (var 0) (var 1))
    (choose (snd p) (var 1) (var 0))
  lam (sigma bit bit) (lam (univ 0) (lam (var 0) (lam (var 1) body)))

private def xorCore : Program (bitCode.prod bitCode) bitCode :=
  .ofTyped (t := xorTerm) ((check_iff _ _).mp (by cbv))

private theorem xor_eval (x y : Bool) :
    xorCore.run (Code.pack (boolVal x) (boolVal y)) = boolVal (x ^^ y) := by
  have e : (evaluate bit (app xorTerm (pair (lit x) (lit y) bit))).map Subtype.val =
      .ok (lit (x ^^ y)) := by cases x <;> cases y <;> cbv
  exact xorCore.run_eq (evaluate_eq.mp e).2.1

def xorBits : Program (bitCode.prod bitCode) bitCode :=
  xorCore.withRun (fun z =>
    let (x,y) := Code.unpack z
    boolVal (boolIso.invFun x ^^ boolIso.invFun y)) (by
      intro z
      obtain ⟨x,y,rfl⟩ := Code.surj z
      exact (xor_eval _ _).symm.trans (by rw [← show boolIso.toFun = boolVal from rfl,
        boolIso.right,boolIso.right]))

variable {a : Code}

def toggle (f : Program a bitCode) : Program (a.prod bitCode) (a.prod bitCode) :=
  let source := Program.first a bitCode
  let target := Program.second a bitCode
  source.pairWith (((source.trans f).pairWith target).trans xorBits)

theorem toggle_action (f : Program a bitCode) (x : a.Elem) (b : Bool) :
    (toggle f).run (Code.pack x (boolVal b)) =
      Code.pack x (boolVal (boolIso.invFun (f.run x) ^^ b)) := by
  change Code.pack x (boolVal (boolIso.invFun (f.run x) ^^ boolIso.invFun (boolIso.toFun b))) = _
  rw [boolIso.left]

theorem toggle_twice (f : Program a bitCode) (z : (a.prod bitCode).Elem) :
    (toggle f).run ((toggle f).run z) = z := by
  obtain ⟨x,y,rfl⟩ := Code.surj z
  rcases bool_cases y with rfl | rfl <;> rw [toggle_action,toggle_action] <;>
    cases boolIso.invFun (f.run x) <;> rfl

def togglePath (f : Program a bitCode) : Route (a.prod bitCode) (a.prod bitCode) :=
  .ua ⟨toggle f,toggle f,toggle_twice f,toggle_twice f⟩

def checkToggle (a : Code) (f : Tm) : Result (Route (a.prod bitCode) (a.prod bitCode)) := do
  let ⟨_,_,h⟩ ← check (a.arr bitCode) f
  return togglePath (.ofTyped h)

theorem checkToggle_iff (a : Code) (f : Tm) :
    (checkToggle a f).isOk ↔ HasType [] f (a.arr bitCode) := by
  rw [← check_iff]
  unfold checkToggle
  cases check (a.arr bitCode) f with
  | error => rfl
  | ok h => cases h; rfl

theorem checkToggle_eq {a : Code} {f : Tm} {p : Route (a.prod bitCode) (a.prod bitCode)} :
    checkToggle a f = .ok p ↔
      ∃ h : HasType [] f (a.arr bitCode), p = togglePath (.ofTyped h) := by
  unfold checkToggle
  cases e : check (a.arr bitCode) f with
  | error =>
    constructor
    · intro eq; cases eq
    · rintro ⟨h,_⟩
      have ok := check_complete h
      rw [e] at ok; contradiction
  | ok v =>
    obtain ⟨_,_,h⟩ := v
    constructor
    · intro eq; cases eq; exact ⟨h,rfl⟩
    · rintro ⟨_,rfl⟩; rfl

end Jihoo.Word
