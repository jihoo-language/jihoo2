import Kernel.Boundary

namespace Jihoo
open Tm

/-- A dependent path is a line checked against two typed endpoints.
    The family binds dimension zero. The endpoints live outside it. -/
structure HasPath (Γ : Ctx) (a x y p : Tm) : Prop where
  line : HasType Γ p (.line a)
  left : Matches Γ (a.dinst Dim.zero) (.dapp p Dim.zero) x
  right : Matches Γ (a.dinst Dim.one) (.dapp p Dim.one) y

inductive PathError where
  | line (why : Failure)
  | endpoint (atOne : Bool) (why : Mismatch)
  deriving DecidableEq, Repr

variable {Γ : Ctx} {a b x y p : Tm}

def checkPathIn (wf : WellFormed Γ) (a x y p : Tm) :
    Verdict PathError (HasPath Γ a x y p) :=
  let checked := ((verifyIn wf (.line a) p).mapError PathError.line).andThen fun h =>
    let v := normalize p (h.normalizes wf)
    let side := fun (i : Bool) (expected : Tm) =>
      let r := Dim.endpoint i
      (matchesIn wf (a.dinst r) (v.dapp r) expected).mapError (PathError.endpoint i)
    (side false x).andThen fun _ => side true y
  checked.adapt ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.line, h.left, h.right⟩⟩

def checkPath := checkPathIn .nil

theorem checkPath_iff (a x y p : Tm) :
    (checkPath a x y p).isOk ↔ HasPath [] a x y p := Verdict.correct _

theorem HasPath.atDim (h : HasPath Γ a x y p) (r : Dim) :
    HasType Γ (.dapp p r) (a.dinst r) := .dapp h.line

theorem Matches.dsub (h : Matches Γ a p x) (θ : Nat → Dim) :
    Matches (Γ.map (Tm.dsub θ)) (a.dsub θ) (p.dsub θ) (x.dsub θ) :=
  ⟨h.1.dsub θ, h.2.dsub θ⟩

theorem HasPath.dsub (h : HasPath Γ a x y p) (θ : Nat → Dim) :
    HasPath (Γ.map (Tm.dsub θ)) (a.dsub (Dim.up θ)) (x.dsub θ) (y.dsub θ) (p.dsub θ) := by
  refine ⟨h.line.dsub θ, ?_, ?_⟩
  · simpa only [dsub_dinst, Tm.dsub, Dim.zero, Dim.subst_endpoint] using h.left.dsub θ
  · simpa only [dsub_dinst, Tm.dsub, Dim.one, Dim.subst_endpoint] using h.right.dsub θ

def Tm.constant (x : Tm) := dlam x.dwk

theorem HasPath.refl (h : HasType Γ x a) : HasPath Γ a.dwk x x x.constant := by
  refine ⟨.dlam (h.dsub Dim.shift), ?_, ?_⟩
  all_goals
    rw [dinst_dwk]
    refine ⟨h, ?_⟩
    exact (Par.dbeta (.refl x.dwk)).steps.conv.trans (by rw [dinst_dwk])

def Tm.reparam (p : Tm) (r : Dim) := dlam (dapp p.dwk r)

def Tm.reindex (a : Tm) (r : Dim) := a.dsub (Dim.cons r Dim.shift)

theorem Tm.reindex_at (a : Tm) (r s : Dim) :
    (a.reindex r).dinst s = a.dinst (r.subst (Dim.single s)) := by
  unfold reindex dinst
  rw [dsub_dsub]
  congr 1; funext i
  cases i <;> simp [Dim.single, Dim.cons, Dim.shift]

theorem Tm.reparam_at (p : Tm) (r s : Dim) :
    Conv (.dapp (p.reparam r) s) (.dapp p (r.subst (Dim.single s))) := by
  apply (Par.dbeta (.refl (dapp p.dwk r))).steps.conv.trans
  rw [dinst, Tm.dsub, ← Tm.dinst, dinst_dwk]

theorem HasType.reparam (h : HasType Γ p (.line a)) (r : Dim) :
    HasType Γ (p.reparam r) (.line (a.reindex r)) := by
  have ht : HasType (Γ.map dwk) (.dapp p.dwk r) ((a.dsub (Dim.up Dim.shift)).dinst r) :=
    .dapp (h.dsub Dim.shift)
  rw [Tm.dinst, dsub_dsub, Dim.up_cons] at ht
  exact .dlam ht

theorem HasPath.reverse (h : HasPath Γ a x y p) :
    HasPath Γ (a.reindex (Dim.var 0).rev) y x (p.reparam (Dim.var 0).rev) := by
  have swap (b : Bool) :
      (Dim.var 0).rev.subst (Dim.single (Dim.endpoint b)) = Dim.endpoint (!b) := by
    simp [Dim.single, Dim.cons]
  refine ⟨h.line.reparam _, ?_, ?_⟩
  · rw [reindex_at, swap]
    refine ⟨h.right.1, (reparam_at _ _ _).trans ?_⟩
    rw [swap]; exact h.right.2
  · rw [reindex_at, swap]
    refine ⟨h.left.1, (reparam_at _ _ _).trans ?_⟩
    rw [swap]; exact h.left.2

/-- Build a line of dependent functions from a pointwise path.
    The endpoints are explicit abstractions. The core has no eta rule. -/
def Tm.funExt (a p : Tm) := dlam (lam a.dwk (dapp p.dwk (.var 0)))

private theorem funExt_at (a p : Tm) (r : Dim) :
    Conv (.dapp (a.funExt p) r) (.lam a (.dapp p r)) := by
  apply (Par.dbeta (.refl (lam a.dwk (dapp p.dwk (.var 0))))).steps.conv.trans
  simp only [dinst, dsub, Dim.subst_var]
  rw [← Tm.dinst, ← Tm.dinst, dinst_dwk, dinst_dwk]
  exact .refl _

theorem HasPath.funExt {i : Nat} (ha : HasType Γ a (.univ i))
    (h : HasPath (a :: Γ) b x y p) :
    HasPath Γ (.pi a.dwk b) (.lam a x) (.lam a y) (a.funExt p) := by
  have ht : HasType (a.dwk :: Γ.map dwk) (.dapp p.dwk (.var 0)) b := by
    have idim : Dim.cons (.var 0) Dim.shift = Dim.var := by funext k; cases k <;> rfl
    have hd : HasType (a.dwk :: Γ.map dwk) (.dapp p.dwk (.var 0))
        ((b.dsub (Dim.up Dim.shift)).dinst (.var 0)) := .dapp (h.line.dsub Dim.shift)
    rwa [Tm.dinst, dsub_dsub, Dim.up_cons, idim, dsub_id] at hd
  refine ⟨.dlam (.lam (ha.dsub Dim.shift) ht), ?_, ?_⟩
  · have typed := HasType.lam ha h.left.1
    have eq := h.left.2.map (.lam a) fun q => .lam (.refl _) q
    refine ⟨?_, (funExt_at _ _ _).trans eq⟩
    rw [dinst, Tm.dsub, ← Tm.dinst, dinst_dwk]; exact typed
  · have typed := HasType.lam ha h.right.1
    have eq := h.right.2.map (.lam a) fun q => .lam (.refl _) q
    refine ⟨?_, (funExt_at _ _ _).trans eq⟩
    rw [dinst, Tm.dsub, ← Tm.dinst, dinst_dwk]; exact typed

def Tm.ap (f p : Tm) := dlam (app f.dwk (dapp p.dwk (.var 0)))

private theorem ap_endpoint {f : Tm} {r : Dim} (wf : WellFormed Γ)
    (hf : HasType Γ f (.pi a b)) (hp : HasType Γ p (.line a.dwk))
    (hx : Matches Γ (a.dwk.dinst r) (.dapp p r) x) :
    Matches Γ ((b.dwk.inst (.dapp p.dwk (.var 0))).dinst r)
      (.dapp (f.ap p) r) (.app f x) := by
  have hx' : HasType Γ x a := by simpa only [dinst_dwk] using hx.1
  have hp' : HasType Γ (.dapp p r) a := by
    have h : HasType Γ (.dapp p r) (a.dwk.dinst r) := .dapp hp
    rwa [dinst_dwk] at h
  obtain ⟨_, hty⟩ := (hf.app hp').valid wf
  constructor
  · rw [dinst, dsub_inst, dsub, ← Tm.dinst, ← Tm.dinst, dinst_dwk, dinst_dwk, Dim.subst_var]
    exact (hf.app hx').conv ((Conv.refl b).inst hx.2.symm) hty
  · apply (Par.dbeta (.refl (app f.dwk (dapp p.dwk (.var 0))))).steps.conv.trans
    rw [dinst, dsub, dsub, ← Tm.dinst, ← Tm.dinst, dinst_dwk, dinst_dwk, Dim.subst_var]
    exact hx.2.map (.app f) (fun h => .app (.refl _) h)

/-- Dependent congruence. The codomain at r is B[p r]. -/
theorem HasPath.ap {f : Tm} (wf : WellFormed Γ) (hf : HasType Γ f (.pi a b))
    (h : HasPath Γ a.dwk x y p) :
    HasPath Γ (b.dwk.inst (.dapp p.dwk (.var 0))) (.app f x) (.app f y) (f.ap p) := by
  have hp : HasType (Γ.map dwk) (.dapp p.dwk (.var 0)) a.dwk := by
    have e : HasType (Γ.map dwk) (.dapp p.dwk (.var 0))
        ((a.dwk.dsub (Dim.up Dim.shift)).dinst (.var 0)) := .dapp (h.line.dsub Dim.shift)
    rwa [dsub_dwk, dinst_dwk] at e
  exact ⟨.dlam (.app (hf.dsub Dim.shift) hp), ap_endpoint wf hf h.line h.left,
    ap_endpoint wf hf h.line h.right⟩

end Jihoo
