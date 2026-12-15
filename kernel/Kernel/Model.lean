import Kernel.NormalForms

/-! A syntactic model for the dependent core. The predicates below
    establish termination and are erased during execution. -/
namespace Jihoo
namespace Model
open Tm

abbrev Pred := Tm → Prop

def functions (P : Pred) (Q : Tm → Pred) : Pred :=
  fun f => Normalizes f ∧ ∀ x, P x → Q x (.app f x)

def pairs (P : Pred) (Q : Tm → Pred) : Pred :=
  fun p => Normalizes p ∧ P (.fst p) ∧ Q (.fst p) (.snd p)

def lines (Q : Dim → Pred) : Pred :=
  fun p => Normalizes p ∧ ∀ r, Q r (.dapp p r)

/-- Interpret types as predicates on raw terms. Neutral types represent
    unknowns in open contexts. Universes refer only to lower levels. -/
inductive Code (n : Nat) (lower : Nat → Pred) : Tm → Pred → Prop where
  | neutral {t} : Neutral t → Code n lower t Neutral
  | univ {t i} : Conv t (.univ i) → i < n → Code n lower t (lower i)
  | pi {t a b P Q} : Conv t (.pi a b) → Code n lower a P →
      (∀ x, P x → Code n lower (b.inst x) (Q x)) → Code n lower t (functions P Q)
  | sigma {t a b P Q} : Conv t (.sigma a b) → Code n lower a P →
      (∀ x, P x → Code n lower (b.inst x) (Q x)) → Code n lower t (pairs P Q)
  | line {t a Q} : Conv t (.line a) → (∀ r, Code n lower (a.dinst r) (Q r)) →
      Code n lower t (lines Q)

def tower : Nat → Nat → Pred
  | 0 => fun _ _ => False
  | n+1 => fun i => if i = n then fun t => ∃ P, Code n (tower n) t P else tower n i

abbrev Meaning (n : Nat) := Code n (tower n)
def universeAt (n : Nat) : Pred := fun t => ∃ P, Meaning n t P

variable {n m i : Nat} {a b t u : Tm} {P R : Pred} {Q : Tm → Pred}

theorem earlier (h : i < n) : tower n i = universeAt i := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [tower]
    split
    · subst_vars; rfl
    · apply ih; omega

theorem cast (h : Meaning n a P) (c : Conv a b) : Meaning n b P := by
  cases h with
  | neutral e => exact .neutral (e.conv c)
  | univ e l => exact .univ (c.symm.trans e) l
  | pi e d r => exact .pi (c.symm.trans e) d r
  | sigma e d r => exact .sigma (c.symm.trans e) d r
  | line e r => exact .line (c.symm.trans e) r

theorem liftLevel (h : Meaning n a P) (l : n ≤ m) : Meaning m a P := by
  induction h with
  | neutral e => exact .neutral e
  | univ e k =>
    have km := Nat.lt_of_lt_of_le k l
    rw [earlier k, ← earlier km]
    exact .univ e km
  | pi e _ _ d r => exact .pi e d r
  | sigma e _ _ d r => exact .sigma e d r
  | line e _ r => exact .line e r

theorem pi_inv (h : Meaning n (.pi a b) R) :
    ∃ P Q, Meaning n a P ∧ (∀ x, P x → Meaning n (b.inst x) (Q x)) ∧ R = functions P Q := by
  cases h with
  | neutral c => rcases c.head rfl with h | h <;> cases h
  | univ c _ | line c _ => cases c.head rfl rfl
  | sigma c _ _ => cases c.head rfl rfl
  | pi c d r =>
    obtain ⟨dom, cod⟩ := c.symm.pi_inv
    exact ⟨_, _, cast d dom, fun x hx => cast (r x hx) (cod.inst (.refl x)), rfl⟩

theorem sigma_inv (h : Meaning n (.sigma a b) R) :
    ∃ P Q, Meaning n a P ∧ (∀ x, P x → Meaning n (b.inst x) (Q x)) ∧ R = pairs P Q := by
  cases h with
  | neutral c => rcases c.head rfl with h | h <;> cases h
  | univ c _ | line c _ => cases c.head rfl rfl
  | pi c _ _ => cases c.head rfl rfl
  | sigma c d r =>
    obtain ⟨dom, cod⟩ := c.symm.sigma_inv
    exact ⟨_, _, cast d dom, fun x hx => cast (r x hx) (cod.inst (.refl x)), rfl⟩

theorem line_inv (h : Meaning n (.line a) R) :
    ∃ Q : Dim → Pred, (∀ r, Meaning n (a.dinst r) (Q r)) ∧ R = lines Q := by
  cases h with
  | neutral c => rcases c.head rfl with h | h <;> cases h
  | univ c _ | pi c _ _ | sigma c _ _ => cases c.head rfl rfl
  | line c r =>
    exact ⟨_, fun d => cast (r d) (c.symm.line_inv.dinst d), rfl⟩

/-- A type's interpretation is independent of its derivation and the
    height of the tower in which it was constructed. -/
theorem unique (h : Meaning n a P) (k : Meaning m a R) : P = R := by
  induction h generalizing m R with
  | neutral e =>
    cases k with
    | neutral => rfl
    | univ c _ | pi c _ _ | sigma c _ _ | line c _ =>
      rcases (e.conv c).head rfl with h | h <;> cases h
  | univ e l =>
    cases cast k e with
    | neutral c => rcases c.head rfl with h | h <;> cases h
    | univ c j => rw [earlier l, earlier j, c.univ_inv]
    | pi c _ _ => cases c.head rfl rfl
    | sigma c _ _ | line c _ => cases c.head rfl rfl
  | pi e _ _ ia ib =>
    obtain ⟨_, _, d, r, rfl⟩ := pi_inv (cast k e)
    cases ia d
    funext f; apply propext
    constructor <;> intro hf <;> refine ⟨hf.1, fun x hx => ?_⟩ <;>
      simpa [ib x hx (r x hx)] using hf.2 x hx
  | sigma e _ _ ia ib =>
    obtain ⟨_, _, d, r, rfl⟩ := sigma_inv (cast k e)
    cases ia d
    funext p; apply propext
    constructor <;> intro hp <;>
      exact ⟨hp.1, hp.2.1, by simpa [ib _ hp.2.1 (r _ hp.2.1)] using hp.2.2⟩
  | line e _ ih =>
    obtain ⟨_, r, rfl⟩ := line_inv (cast k e)
    have same := funext (fun d => ih d (r d))
    rw [same]

theorem stable (h : Meaning n a P) (eq : Conv t u) (ht : P t) : P u := by
  induction h generalizing t u with
  | neutral => exact ht.conv eq
  | univ e k =>
    rw [earlier k] at ht ⊢
    obtain ⟨_, p⟩ := ht
    exact ⟨_, cast p eq⟩
  | pi _ _ _ _ ir =>
    exact ⟨ht.1.conv eq, fun x hx => ir x hx (eq.map (.app · x) fun p => .app p (.refl _)) (ht.2 x hx)⟩
  | sigma _ _ r idom ir =>
    have first := eq.map Tm.fst fun p => .fst p
    have hx := idom first ht.2.1
    have he := unique (cast (r _ ht.2.1) ((Conv.refl _).inst first)) (r _ hx)
    have hy := ir _ ht.2.1 (eq.map Tm.snd fun p => .snd p) ht.2.2
    exact ⟨ht.1.conv eq, hx, he ▸ hy⟩
  | line _ _ ih =>
    exact ⟨ht.1.conv eq, fun r => ih r (eq.map (.dapp · r) Par.dapp) (ht.2 r)⟩

/-- Every semantic type normalizes. Its interpretation contains all
    neutrals and consists entirely of normalizing terms. -/
theorem bounds (h : Meaning n a P) :
    Normalizes a ∧ (∀ x, Neutral x → P x) ∧ (∀ x, P x → Normalizes x) := by
  induction n using Nat.strongRecOn generalizing a P with
  | ind n lower =>
    induction h with
    | neutral e => exact ⟨e.normalizes, fun _ hx => hx, fun _ hx => hx.normalizes⟩
    | univ c l =>
      rw [earlier l]
      refine ⟨Normalizes.conv ⟨_, .refl _, rfl⟩ c.symm, fun _ hx => ⟨_, .neutral hx⟩, ?_⟩
      rintro x ⟨_, d⟩
      exact (lower _ l d).1
    | @pi t a b P Q c _ _ ia ib =>
      have body : Normalizes b := .under fun k => (ib _ (ia.2.1 _ (.var k))).1
      refine ⟨(ia.1.pi body).conv c.symm, ?_, fun _ hx => hx.1⟩
      intro f hf
      exact ⟨hf.normalizes, fun x hx => (ib _ hx).2.1 _ (hf.app (ia.2.2 x hx))⟩
    | @sigma t a b P Q c _ _ ia ib =>
      have body : Normalizes b := .under fun k => (ib _ (ia.2.1 _ (.var k))).1
      refine ⟨(ia.1.sigma body).conv c.symm, ?_, fun _ hx => hx.1⟩
      intro p hp
      have hx := ia.2.1 _ hp.fst
      exact ⟨hp.normalizes, hx, (ib _ hx).2.1 _ hp.snd⟩
    | @line t a Q c _ ih =>
      have body : Normalizes a := .dim_under fun k => (ih (.var k)).1
      refine ⟨body.line.conv c.symm, ?_, fun _ hx => hx.1⟩
      intro p hp
      exact ⟨hp.normalizes, fun r => (ih r).2.1 _ (hp.dapp r)⟩

def Realizes (n : Nat) (t a : Tm) := ∃ P, Meaning n a P ∧ P t

theorem Realizes.normalizes (h : Realizes n t a) : Normalizes t := by
  obtain ⟨_, d, p⟩ := h
  exact (bounds d).2.2 _ p

theorem Realizes.lift (h : Realizes n t a) (l : n ≤ m) : Realizes m t a := by
  obtain ⟨_, d, p⟩ := h
  exact ⟨_, liftLevel d l, p⟩

theorem Realizes.use (h : Realizes n t a) (d : Meaning m a P) : P t := by
  obtain ⟨_, k, p⟩ := h
  cases unique k d
  exact p

theorem Realizes.castType (h : Realizes n t a) (e : Conv a b) : Realizes n t b := by
  obtain ⟨_, d, p⟩ := h
  exact ⟨_, cast d e, p⟩

theorem sortMeaning (i : Nat) : Meaning (i+1) (.univ i) (universeAt i) := by
  rw [← earlier (Nat.lt_succ_self i)]
  exact .univ (.refl _) (Nat.lt_succ_self i)

theorem Realizes.asType (h : Realizes n t (.univ i)) : ∃ P, Meaning i t P :=
  h.use (sortMeaning i)

theorem inSort (h : Meaning i t P) : Realizes (i+1) t (.univ i) :=
  ⟨_, sortMeaning i, P, h⟩

/-- Give every instance its uniquely determined predicate. This avoids
    choosing witnesses for a whole family of existential statements. -/
private theorem predicates {α : Type} {P : α → Prop} {b : α → Tm} (h : ∀ x, P x → ∃ R, Meaning n (b x) R) :
    ∃ Q : α → Pred, ∀ x, P x → Meaning n (b x) (Q x) := by
  refine ⟨fun x t => ∀ R, Meaning n (b x) R → R t, ?_⟩
  intro x hx
  obtain ⟨R, d⟩ := h x hx
  have eq : R = fun t => ∀ S, Meaning n (b x) S → S t := by
    funext t; apply propext
    exact ⟨fun ht _ e => unique d e ▸ ht, fun ht => ht _ d⟩
  rw [eq] at d
  exact d

theorem family {b : Tm} (h : ∀ x, P x → ∃ R, Meaning n (b.inst x) R) :
    ∃ Q : Tm → Pred, ∀ x, P x → Meaning n (b.inst x) (Q x) := predicates (b := b.inst) h

private theorem dimFamily {b : Tm} (h : ∀ r, ∃ R, Meaning n (b.dinst r) R) :
    ∃ Q : Dim → Pred, ∀ r, Meaning n (b.dinst r) (Q r) := by
  obtain ⟨Q, p⟩ := predicates (P := fun _ => True) (b := b.dinst) (fun r _ => h r)
  exact ⟨Q, fun r => p r trivial⟩

def Env (n : Nat) (Γ : Ctx) (σ : Nat → Tm) :=
  ∀ {k a}, Lookup Γ k a → Realizes n (σ k) (a.subst σ)

variable {Γ : Ctx} {σ : Nat → Tm}

def extend (σ : Nat → Tm) (x : Tm) : Nat → Tm
  | 0 => x
  | k+1 => σ k

theorem under (t : Tm) (σ : Nat → Tm) (x : Tm) :
    t.subst (extend σ x) = (t.subst (up σ)).inst x := by
  unfold inst
  rw [subst_subst]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => exact (inst_wk (σ i) x).symm

theorem Env.cons (e : Env n Γ σ) (hx : Realizes m t (a.subst σ)) :
    Env (max n m) (a :: Γ) (extend σ t) := by
  intro k b l
  have eq (v : Tm) : v.wk.subst (extend σ t) = v.subst σ := by
    rw [wk, subst_rename]; rfl
  cases l with
  | here => rw [eq]; exact hx.lift (Nat.le_max_right _ _)
  | there p => rw [eq]; exact (e p).lift (Nat.le_max_left _ _)

private theorem domains {j k : Nat} (e : Env n Γ σ)
    (ha : Realizes m (a.subst σ) (.univ i))
    (hb : ∀ δ, Env (max n i) (a :: Γ) δ → Realizes k (b.subst δ) (.univ j)) :
    ∃ (P : Pred) (Q : Tm → Pred), Meaning (max i j) (a.subst σ) P ∧
      (∀ x, P x → Meaning (max i j) ((b.subst (up σ)).inst x) (Q x)) := by
  obtain ⟨P, d⟩ := ha.asType
  refine ⟨P, ?_⟩
  have h (x) (hx : P x) : ∃ R, Meaning j ((b.subst (up σ)).inst x) R := by
    rw [← under]
    exact (hb _ (e.cons (m := i) ⟨_, d, hx⟩)).asType
  obtain ⟨Q, r⟩ := family h
  exact ⟨Q, liftLevel d (Nat.le_max_left _ _), fun x hx => liftLevel (r x hx) (Nat.le_max_right _ _)⟩

private theorem underDim (t : Tm) (θ : Nat → Dim) (σ : Nat → Tm) (r : Dim) :
    ((t.dsub (Dim.up θ)).subst (dwk ∘ σ)).dinst r = (t.dsub (Dim.cons r θ)).subst σ := by
  rw [← subst_dinst, dinst, dsub_dsub, Dim.up_cons]

private theorem Env.consDim {θ : Nat → Dim} (e : Env n (Γ.map (dsub θ)) σ) (r : Dim) :
    Env n ((Γ.map dwk).map (dsub (Dim.cons r θ))) σ := by
  have eq : dsub (Dim.cons r θ) ∘ dwk = dsub θ := by
    funext t
    simp only [Function.comp_apply, dwk, dsub_dsub, Dim.shift_cons]
  rwa [List.map_map, eq]

/-- All instances of a derivation have a common bound on their level.
    In the lambda case this makes the bound independent of the argument. -/
theorem fundamentalAll (h : HasType Γ t a) (n : Nat) :
    ∃ m, ∀ θ σ, Env n (Γ.map (dsub θ)) σ →
      Realizes m ((t.dsub θ).subst σ) ((a.dsub θ).subst σ) := by
  induction h generalizing n with
  | var l => exact ⟨n, fun θ _ e => e (l.dsub θ)⟩
  | univ i => exact ⟨i+2, fun _ _ _ => inSort (sortMeaning i)⟩
  | @pi Γ a b i j _ _ ia ib =>
    obtain ⟨_, dom⟩ := ia n
    obtain ⟨_, cod⟩ := ib (max n i)
    refine ⟨max i j + 1, fun θ σ e => ?_⟩
    obtain ⟨_, _, d, r⟩ := domains e (dom θ σ e) (cod θ)
    exact inSort (.pi (.refl _) d r)
  | @sigma Γ a b i j _ _ ia ib =>
    obtain ⟨_, dom⟩ := ia n
    obtain ⟨_, cod⟩ := ib (max n i)
    refine ⟨max i j + 1, fun θ σ e => ?_⟩
    obtain ⟨_, _, d, r⟩ := domains e (dom θ σ e) (cod θ)
    exact inSort (.sigma (.refl _) d r)
  | @lam Γ a b t i _ _ ia it =>
    obtain ⟨_, dom⟩ := ia n
    obtain ⟨j, body⟩ := it (max n i)
    refine ⟨max i j, fun θ σ e => ?_⟩
    obtain ⟨P, d⟩ := (dom θ σ e).asType
    have ht (x) (hx : P x) :
        Realizes j (((t.dsub θ).subst (up σ)).inst x) (((b.dsub θ).subst (up σ)).inst x) := by
      rw [← under, ← under]
      exact body θ _ (e.cons (m := i) ⟨_, d, hx⟩)
    have h (x) (hx : P x) : ∃ R, Meaning j (((b.dsub θ).subst (up σ)).inst x) R := by
      obtain ⟨_, q, _⟩ := ht x hx
      exact ⟨_, q⟩
    obtain ⟨Q, r⟩ := family h
    refine ⟨functions P Q, .pi (.refl _) (liftLevel d (Nat.le_max_left _ _))
      (fun x hx => liftLevel (r x hx) (Nat.le_max_right _ _)), ?_⟩
    have bodyNorm : Normalizes ((t.dsub θ).subst (up σ)) :=
      .under fun l => (ht _ ((bounds d).2.1 _ (.var l))).normalizes
    refine ⟨(bounds d).1.lam bodyNorm, fun x hx => ?_⟩
    exact stable (r x hx) (Par.beta (.refl _) (.refl _)).steps.conv.symm ((ht x hx).use (r x hx))
  | app _ _ ifn ix =>
    obtain ⟨m, fn⟩ := ifn n
    obtain ⟨_, arg⟩ := ix n
    refine ⟨m, fun θ σ e => ?_⟩
    obtain ⟨_, code, hf⟩ := fn θ σ e
    obtain ⟨_, _, d, r, rfl⟩ := pi_inv code
    have hx := (arg θ σ e).use d
    rw [dsub_inst, subst_inst]
    exact ⟨_, r _ hx, hf.2 _ hx⟩
  | @pair Γ x y a b i _ _ _ ix ib iy =>
    obtain ⟨m, first⟩ := ix n
    obtain ⟨_, cod⟩ := ib (max n m)
    obtain ⟨_, second⟩ := iy n
    refine ⟨max m i, fun θ σ e => ?_⟩
    obtain ⟨P, d, hx⟩ := first θ σ e
    have h (z) (hz : P z) : ∃ R, Meaning i (((b.dsub θ).subst (up σ)).inst z) R := by
      rw [← under]
      exact (cod θ _ (e.cons (m := m) ⟨_, d, hz⟩)).asType
    obtain ⟨Q, r⟩ := family h
    refine ⟨pairs P Q, .sigma (.refl _) (liftLevel d (Nat.le_max_left _ _))
      (fun z hz => liftLevel (r z hz) (Nat.le_max_right _ _)), ?_⟩
    let p := ((Tm.pair x y b).dsub θ).subst σ
    have proj : Conv (.fst p) ((x.dsub θ).subst σ) := (Par.first (.refl _)).steps.conv
    have hp := stable d proj.symm hx
    have hy := second θ σ e
    rw [dsub_inst, subst_inst] at hy
    have familyNorm : Normalizes ((b.dsub θ).subst (up σ)) :=
      .under fun l => (bounds (r _ ((bounds d).2.1 _ (.var l)))).1
    exact ⟨((bounds d).2.2 _ hx).pair hy.normalizes familyNorm, hp, stable (r _ hp) (Par.second (.refl _)).steps.conv.symm
      ((hy.castType ((Conv.refl _).inst proj.symm)).use (r _ hp))⟩
  | fst _ ip =>
    obtain ⟨m, pair⟩ := ip n
    refine ⟨m, fun θ σ e => ?_⟩
    obtain ⟨_, code, hp⟩ := pair θ σ e
    obtain ⟨_, _, d, _, rfl⟩ := sigma_inv code
    exact ⟨_, d, hp.2.1⟩
  | snd _ ip =>
    obtain ⟨m, pair⟩ := ip n
    refine ⟨m, fun θ σ e => ?_⟩
    obtain ⟨_, code, hp⟩ := pair θ σ e
    obtain ⟨_, _, _, r, rfl⟩ := sigma_inv code
    rw [dsub_inst, subst_inst]
    exact ⟨_, r _ hp.2.1, hp.2.2⟩
  | @line Γ a i _ ia =>
    obtain ⟨_, fam⟩ := ia n
    refine ⟨i+1, fun θ σ e => ?_⟩
    let b := (a.dsub (Dim.up θ)).subst (dwk ∘ σ)
    have h (r : Dim) : ∃ R, Meaning i (b.dinst r) R := by
      unfold b
      rw [underDim]
      exact (fam _ _ (e.consDim r)).asType
    obtain ⟨Q, q⟩ := dimFamily h
    exact inSort (.line (.refl _) q)
  | @dlam Γ t a _ it =>
    obtain ⟨m, body⟩ := it n
    refine ⟨m, fun θ σ e => ?_⟩
    let u := (t.dsub (Dim.up θ)).subst (dwk ∘ σ)
    let b := (a.dsub (Dim.up θ)).subst (dwk ∘ σ)
    have ht (r : Dim) : Realizes m (u.dinst r) (b.dinst r) := by
      unfold b u
      rw [underDim, underDim]
      exact body _ _ (e.consDim r)
    have h (r : Dim) : ∃ R, Meaning m (b.dinst r) R := by
      obtain ⟨_, d, _⟩ := ht r
      exact ⟨_, d⟩
    obtain ⟨Q, q⟩ := dimFamily h
    have hn : Normalizes u := .dim_under fun k => (ht (.var k)).normalizes
    refine ⟨lines Q, .line (.refl b.line) q, hn.dlam, fun r => ?_⟩
    exact stable (q r) (Par.dbeta (.refl u)).steps.conv.symm ((ht r).use (q r))
  | dapp _ ip =>
    obtain ⟨m, path⟩ := ip n
    refine ⟨m, fun θ σ e => ?_⟩
    obtain ⟨_, code, hp⟩ := path θ σ e
    obtain ⟨_, q, rfl⟩ := line_inv code
    rw [dsub_dinst, subst_dinst]
    exact ⟨_, q _, hp.2 _⟩
  | conv _ eq _ it _ =>
    obtain ⟨m, tm⟩ := it n
    exact ⟨m, fun θ σ e => (tm θ σ e).castType ((eq.dsub θ).map _ fun p => p.subst fun _ => .refl _)⟩

theorem fundamental (h : HasType Γ t a) (n : Nat) :
    ∃ m, ∀ σ, Env n Γ σ → Realizes m (t.subst σ) (a.subst σ) := by
  obtain ⟨m, all⟩ := fundamentalAll h n
  have e : dsub Dim.var = id := funext dsub_id
  exact ⟨m, by simpa only [e, List.map_id, id_eq] using all Dim.var⟩

/-- Well-formed contexts admit neutral substitutions, including the
    identity. This lets the fundamental lemma apply under open binders. -/
theorem neutral_env (wf : WellFormed Γ) :
    ∃ n, ∀ σ, (∀ i, Neutral (σ i)) → Env n Γ σ := by
  induction wf with
  | nil => exact ⟨0, fun _ _ _ _ h => by cases h⟩
  | @cons Γ a i _ ha ih =>
    obtain ⟨n, env⟩ := ih
    obtain ⟨_, ty⟩ := fundamental ha n
    refine ⟨max n i, fun σ neu => ?_⟩
    have tail : Env n Γ (σ ∘ Nat.succ) := env (σ ∘ Nat.succ) (fun k => neu (k+1))
    obtain ⟨_, d⟩ := (ty _ tail).asType
    have split : extend (σ ∘ Nat.succ) (σ 0) = σ := by funext k; cases k <;> rfl
    rw [← split]
    intro k b l
    exact tail.cons (m := i) (a := a) ⟨_, d, (bounds d).2.1 _ (neu 0)⟩ l

end Model

theorem HasType.normalizes {Γ t a} (h : HasType Γ t a) (wf : WellFormed Γ) :
    Normalizes t := by
  obtain ⟨n, env⟩ := Model.neutral_env wf
  obtain ⟨_, interpret⟩ := Model.fundamental h n
  simpa using (interpret _ (env _ Neutral.var)).normalizes

end Jihoo
