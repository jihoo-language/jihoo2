import Kernel.Check
import Kernel.Properties

/-! Completeness is independent of the certificates carried on success.
    A derivation for the supplied term guarantees a successful run. -/
namespace Jihoo
open Tm

variable {Γ : Ctx} {a t : Tm} {i : Nat}

private theorem bind_ok {α β : Type} {r : Result α} {f : α → Result β} (h : r.isOk)
    (next : ∀ x, (f x).isOk) : (r >>= f).isOk := by
  cases r with
  | error => contradiction
  | ok x => exact next x

private theorem lookup_some (l : Lookup Γ i a) : ∃ x, lookup Γ i = some x := by
  induction l with
  | here => exact ⟨_, rfl⟩
  | there _ ih =>
    obtain ⟨x, e⟩ := ih
    rw [lookup, e]
    exact ⟨_, rfl⟩

private theorem head_ok {wf : WellFormed Γ} {r : Inferred Γ t}
    (h : HasType Γ t a) (done : headStep a = none) :
    (headType wf r).val.head = a.head :=
  ((headType wf r).property.1.unique h).head (headType wf r).property.2 done

private theorem level_ok {wf : WellFormed Γ} {r : Inferred Γ t}
    (h : HasType Γ t (.univ i)) : (level wf r).isOk := by
  unfold level
  have e := head_ok (wf := wf) (r := r) h rfl
  generalize headType wf r = v at *
  cases v with
  | mk b hb =>
    cases b <;> cases e
    rfl

theorem infer_complete (h : HasType Γ t a) (wf : WellFormed Γ) :
    (infer Γ wf t).isOk := by
  induction t generalizing Γ a with
  | var =>
    obtain ⟨_, l, _⟩ := premises h
    obtain ⟨_, e⟩ := lookup_some l
    rw [infer, e]
    rfl
  | univ => rw [infer]; rfl
  | pi _ _ ia ib | sigma _ _ ia ib =>
    obtain ⟨_, ⟨_, _, ha, hb, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ia ha wf)
    intro x
    apply bind_ok (level_ok ha)
    rintro ⟨_, dom⟩
    apply bind_ok (ib hb (wf.cons dom))
    intro y
    apply bind_ok (level_ok hb)
    rintro ⟨_, _⟩
    rfl
  | lam _ _ ia it =>
    obtain ⟨_, ⟨_, _, ha, ht, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ia ha wf)
    intro x
    apply bind_ok (level_ok ha)
    rintro ⟨_, dom⟩
    apply bind_ok (it ht (wf.cons dom))
    rintro ⟨_, _⟩
    rfl
  | app _ _ ifn ix =>
    obtain ⟨_, ⟨_, _, hf, hx, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ifn hf wf)
    intro f
    have eq := head_ok (wf := wf) (r := f) hf rfl
    generalize headType wf f = v at *
    obtain ⟨b, hb, _⟩ := v
    cases b <;> cases eq
    apply bind_ok (ix hx wf)
    rintro ⟨_, arg⟩
    have c := (arg.unique hx).trans (hf.unique hb).pi_inv.1
    dsimp only
    split
    · rfl
    · rename_i no; exact (no c (Subsingleton.elim _ _)).elim
  | pair _ _ _ ix iy ib =>
    obtain ⟨_, ⟨_, _, hx, hb, hy, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ix hx wf)
    rintro ⟨a', first⟩
    obtain ⟨_, ha⟩ := hx.valid wf
    obtain ⟨_, ha'⟩ := first.valid wf
    have family := hb.changeDomain ha (hx.unique first)
    apply bind_ok (ib family (wf.cons ha'))
    intro b
    apply bind_ok (level_ok family)
    rintro ⟨_, _⟩
    apply bind_ok (iy hy wf)
    rintro ⟨_, second⟩
    have c := second.unique hy
    dsimp only
    split
    · rfl
    · rename_i no; exact (no c (Subsingleton.elim _ _)).elim
  | fst _ ip | snd _ ip =>
    obtain ⟨_, ⟨_, _, hp, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ip hp wf)
    intro p
    have eq := head_ok (wf := wf) (r := p) hp rfl
    generalize headType wf p = v at *
    obtain ⟨b, _, _⟩ := v
    cases b <;> cases eq
    rfl
  | line _ ia =>
    obtain ⟨_, ⟨_, ha, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ia ha (wf.dsub Dim.shift))
    intro a
    apply bind_ok (level_ok ha)
    rintro ⟨_, _⟩
    rfl
  | dlam _ it =>
    obtain ⟨_, ⟨_, ht, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (it ht (wf.dsub Dim.shift))
    rintro ⟨_, _⟩
    rfl
  | dapp _ _ ip =>
    obtain ⟨_, ⟨_, hp, _⟩, _⟩ := premises h
    rw [infer]
    apply bind_ok (ip hp wf)
    intro p
    have eq := head_ok (wf := wf) (r := p) hp rfl
    generalize headType wf p = v at *
    obtain ⟨b, _, _⟩ := v
    cases b <;> cases eq
    rfl

theorem inferLevel_complete (wf : WellFormed Γ) (h : HasType Γ a (.univ i)) :
    (inferLevel wf a).isOk := by
  unfold inferLevel
  apply bind_ok (infer_complete h wf)
  intro r
  exact level_ok h

theorem checkIn_complete (wf : WellFormed Γ) (h : HasType Γ t a) : (checkIn wf a t).isOk := by
  obtain ⟨_, ha⟩ := h.valid wf
  unfold checkIn
  apply bind_ok (inferLevel_complete wf ha)
  rintro ⟨_, _⟩
  apply bind_ok (infer_complete h wf)
  rintro ⟨_, ht⟩
  have c := ht.unique h
  dsimp only
  split
  · rfl
  · rename_i no; exact (no c (Subsingleton.elim _ _)).elim

theorem checkIn_iff (wf : WellFormed Γ) (goal candidate : Tm) :
    (checkIn wf goal candidate).isOk ↔ HasType Γ candidate goal := by
  refine ⟨?_, checkIn_complete wf⟩
  cases checkIn wf goal candidate with
  | error => exact fun h => by cases h
  | ok r => exact fun _ => r.property.2

theorem check_complete (h : HasType [] t a) : (check a t).isOk := checkIn_complete .nil h

theorem check_iff (goal candidate : Tm) :
    (check goal candidate).isOk ↔ HasType [] candidate goal :=
  ⟨fun h => (check_sound h).2, check_complete⟩

end Jihoo
