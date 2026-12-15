import Kernel.Rules

/-! Compare composed programs without expanding their shared subterms.
    Both sharing and pointer equality have structural fallback definitions.
    The decision always carries a proof about the original terms. -/
namespace Jihoo.Tm

private def both {p q : Prop} (x : Decidable p) (y : Unit → Decidable q) : Decidable (p ∧ q) :=
  match x with
  | .isTrue h => match y () with
    | .isTrue e => .isTrue ⟨h,e⟩
    | .isFalse n => .isFalse fun e => n e.2
  | .isFalse n => .isFalse fun e => n e.1

-- Map the evidence only. Casting the decision itself along an
-- equality of propositions would block reduction inside Lean.
private def liftDecision {p q : Prop} (h : p = q) (d : Decidable q) : Decidable p :=
  @decidable_of_iff p q (Iff.of_eq h.symm) d

-- Stop on the first difference. At each child, shared references
-- allow a whole common subtree to be skipped.
private def scan (x y : Tm) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    match x, y with
    | .pi a b, .pi u v => liftDecision (pi.injEq a b u v) (both (scan a u) (fun _ => scan b v))
    | .lam a b, .lam u v => liftDecision (lam.injEq a b u v) (both (scan a u) (fun _ => scan b v))
    | .app a b, .app u v => liftDecision (app.injEq a b u v) (both (scan a u) (fun _ => scan b v))
    | .sigma a b, .sigma u v => liftDecision (sigma.injEq a b u v) (both (scan a u) (fun _ => scan b v))
    | .pair a b c, .pair u v w =>
      liftDecision (pair.injEq a b c u v w) (both (scan a u) (fun _ => both (scan b v) (fun _ => scan c w)))
    | .fst a, .fst b => liftDecision (fst.injEq a b) (scan a b)
    | .snd a, .snd b => liftDecision (snd.injEq a b) (scan a b)
    | .line a, .line b => liftDecision (line.injEq a b) (scan a b)
    | .dlam a, .dlam b => liftDecision (dlam.injEq a b) (scan a b)
    | .dapp a d, .dapp b e => liftDecision (dapp.injEq a d b e) (both (scan a b) (fun _ => decEq d e))
    | a, b => decEq a b

/-- An inverse can be assembled independently from the original
    program. Share common subterms of both trees before comparing. -/
def sameSyntax (x y : Tm) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    let p := ShareCommon.shareCommon' (x,y)
    scan p.1 p.2

end Jihoo.Tm
