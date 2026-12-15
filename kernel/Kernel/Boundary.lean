import Kernel.Verdict

namespace Jihoo
open Tm

variable {Γ : Ctx} {a t u : Tm}

def NormalForm.dsub (v : NormalForm t) (θ : Nat → Dim) : NormalForm (t.dsub θ) :=
  ⟨v.val.dsub θ, v.property.1.map _ (fun p => p.dsub θ), by rw [normal_dsub]; exact v.property.2⟩

private def atNormal (v : Tm) (done : v.normal) (r : Dim) : NormalForm (.dapp v r) := by
  cases v
  case dlam b =>
    have h : b.normal := done
    exact ⟨b.dinst r, (Par.dbeta (.refl b)).steps, by rwa [dinst, normal_dsub]⟩
  all_goals exact ⟨_, .refl _, by simp [normal, head] at done ⊢ <;> exact done⟩

/-- Evaluate a line once. Taking an endpoint of its normal form only
    needs dimension substitution, even under an ordinary binder. -/
def NormalForm.dapp (v : NormalForm t) (r : Dim) : NormalForm (.dapp t r) :=
  let w := atNormal v.val v.property.2 r
  ⟨w.val, (v.property.1.map (.dapp · r) Par.dapp).trans w.property.1, w.property.2⟩

/-- A proposed boundary must itself be well typed. Conversion alone
    would let a discarded ill-typed argument pass unnoticed. -/
def Matches (Γ : Ctx) (a t expected : Tm) := HasType Γ expected a ∧ Conv t expected

theorem Matches.dsub (h : Matches Γ a t u) (θ : Nat → Dim) :
    Matches (Γ.map (Tm.dsub θ)) (a.dsub θ) (t.dsub θ) (u.dsub θ) :=
  ⟨h.1.dsub θ, h.2.dsub θ⟩

inductive Mismatch where
  | invalid (error : Failure)
  | different (expected actual : Tm)
  deriving DecidableEq, Repr

def matchesIn (wf : WellFormed Γ) (a : Tm) (v : NormalForm t) (expected : Tm)
    (ht : HasType Γ t a) : Verdict Mismatch (Matches Γ a t expected) :=
  -- Preservation already types the exact normal form. All other
  -- proposed terms still need a check before conversion.
  if e : v.val = expected then
    .ok ⟨e ▸ ht.preserveSteps wf v.property.1, e ▸ v.property.1.conv⟩
  else
    ((verifyIn wf a expected).mapError Mismatch.invalid).andThen fun hx =>
      let x := normalize expected (hx.normalizes wf)
      if e : v.val = x.val then .ok ⟨_, v.property.1, e.symm ▸ x.property.1⟩
      else .error (.different x.val v.val) (fun c => e (normalForm_unique v x c))

end Jihoo
