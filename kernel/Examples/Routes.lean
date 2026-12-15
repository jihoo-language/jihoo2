import Word.Value

namespace Jihoo.Examples
open Tm Kan Word

def negate : Program bitCode bitCode := .ofTyped (t := flip) ((check_iff _ _).mp (by cbv))

theorem negate_run (b : Bool) : negate.run (boolVal b) = boolVal (!b) := by
  have e : (evaluate bit (app flip (lit b))).map Subtype.val = .ok (lit (!b)) := by
    cases b <;> cbv
  have c := (negate.runs (boolVal b)).confluent (evaluate_eq.mp e).2.1
  exact Subtype.ext (c.normal (negate.run _).property.2 (normal _))

theorem negate_twice (x : bitCode.Elem) : negate.run (negate.run x) = x := by
  rcases bool_cases x with rfl | rfl <;> rw [negate_run,negate_run,Bool.not_not]

def flipRoute : Route bitCode bitCode :=
  .ua ⟨negate,negate,negate_twice,negate_twice⟩

theorem verify_flip : Route.verify bits bits flip flip = .ok flipRoute :=
  (Route.verify_eq _ _ _ _ _).mpr ⟨flipRoute.code.certified,rfl⟩

theorem flip_action (b : Bool) :
    Code.family.transport flipRoute.path (boolVal b) = boolVal (!b) :=
  (flipRoute.transport _).trans (negate_run b)

theorem flip_nontrivial : ¬ flipRoute.path.Homotopic (Route.refl bitCode).path := by
  intro h
  have e := (flipRoute.homotopic_iff _).mp h (boolVal false)
  change negate.run _ = (Program.identity _).run _ at e
  rw [negate_run, Program.run_id] at e
  cases e

theorem flip_square :
    (flipRoute.trans flipRoute).path.Homotopic (Route.refl bitCode).path := by
  apply (Route.homotopic_iff _ _).mpr
  intro x
  change (negate.trans negate).run x = (Program.identity _).run x
  rw [Program.run_trans, negate_twice, Program.run_id]

def sampleRoute (r : Dim) : Route bitCode.lines bitCode :=
  .ua (.sections boolDecoder rfl r)

theorem verify_sample (r : Dim) :
    Route.verify bits.lines bits (lam (line bit) (dapp (var 0) r)) (lam bit (dlam (var 0))) =
      .ok (sampleRoute r) :=
  (Route.verify_eq _ _ _ _ _).mpr ⟨(sampleRoute r).code.certified, rfl⟩

end Jihoo.Examples
