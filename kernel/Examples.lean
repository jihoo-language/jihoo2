import Kernel

/-! Objects built from the core alone. Each declaration below is ordinary
    Lean data. Only the explicit calls to the checker certify these terms. -/
namespace Jihoo.Examples
open Tm

-- A Boolean chooses one of two inputs of the same type.
def bit := pi (univ 0) (pi (var 0) (pi (var 1) (var 2)))
def yes := lam (univ 0) (lam (var 0) (lam (var 1) (var 1)))
def no := lam (univ 0) (lam (var 0) (lam (var 1) (var 0)))

-- λ b A x y. b A y x
def flip := lam bit (lam (univ 0) (lam (var 0) (lam (var 1)
  (app (app (app (var 3) (var 2)) (var 0)) (var 1)))))

-- Leibniz equality. A proof transports evidence for every predicate
-- on bits from the left endpoint to the right endpoint.
def predicate := pi bit (univ 1)

def equal (x y : Tm) :=
  pi predicate (pi (app (var 0) x.wk) (app (var 1) y.wk.wk))

def reflexivity (x : Tm) :=
  lam predicate (lam (app (var 0) x.wk) (var 0))

-- ∀ x y z, x = y → y = z → x = z
def transitivity :=
  pi bit (pi bit (pi bit (pi (equal (var 2) (var 1))
    (pi (equal (var 2) (var 1)) (equal (var 4) (var 2))))))

-- λ x y z xy yz P h. yz P (xy P h)
def compose :=
  lam bit (lam bit (lam bit (lam (equal (var 2) (var 1))
    (lam (equal (var 2) (var 1)) (lam predicate (lam (app (var 0) (var 5))
      (app (app (var 2) (var 1)) (app (app (var 3) (var 1)) (var 0)))))))))

theorem flip_no : HasType [] (reflexivity yes) (equal (app flip no) yes) :=
  (check_iff _ _).mp (by cbv)

theorem transitive : HasType [] compose transitivity :=
  (check_iff _ _).mp (by cbv)

example : (evaluate bit (app flip no)).map Subtype.val = .ok yes := by cbv
example : (check (equal (app flip no) no) (reflexivity yes)).isOk = false := by cbv

end Jihoo.Examples
