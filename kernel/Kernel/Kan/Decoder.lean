import Kernel.Kan.Program
import Kernel.Runtime

/-! A decoder recovers typed normal forms from their runtime values.
    Erasure need not be injective for an arbitrary type. -/
namespace Jihoo.Kan
open Tm

structure Decoder (a : Code) where
  decode : Run → Option a.Elem
  left : ∀ x : a.Elem, decode x.val.erase = some x

namespace Program
variable {a b : Code} (p : Program a b)

/-- A change of type can be a no-op on runtime data. -/
def ErasedId := Conv p.term.erase.embed (Run.lam (.var 0)).embed

theorem run_erased_id (h : p.ErasedId) (x : a.Elem) :
    (p.run x).val.erase = x.val.erase := by
  have beta : Steps (app (Run.lam (.var 0)).embed x.val.erase.embed) x.val.erase.embed :=
    (Par.beta (.refl (var 0)) (.refl x.val.erase.embed)).steps
  have e := h.map (.app · x.val.erase.embed) fun s => .app s (.refl _)
  have c := (p.runs x).erase.conv.symm.trans (e.trans beta.conv)
  exact Run.embed_inj (c.normal
    ((p.run x).property.1.erase_normal (p.run x).property.2)
    (x.property.1.erase_normal x.property.2))

end Program

namespace Decoder
variable {a b : Code} (d : Decoder b)
include d

theorem injective {x y : b.Elem} (e : x.val.erase = y.val.erase) : x = y := by
  have v := congrArg d.decode e
  rw [d.left, d.left] at v
  exact Option.some.inj v

theorem produces {t : Tm} (h : HasType [] t b.ty) {r : Run} (v : t.erase.Produces r) :
    d.decode r = some (b.reduce t h) := by
  have target : t.erase.Produces (b.reduce t h).val.erase :=
    ⟨(b.reduces h).erase, by
      rw [← Run.embed_normal]
      exact (b.reduce t h).property.1.erase_normal (b.reduce t h).property.2⟩
  rw [v.unique target, d.left]

private def recover {t : Tm} (h : HasType [] t b.ty) (v : { r // t.erase.Produces r }) :
    { x : b.Elem // x = b.reduce t h } :=
  match e : d.decode v.val with
  | some x => ⟨x, Option.some.inj (e.symm.trans (d.produces h v.property))⟩
  | none => by
    have done := d.produces h v.property
    rw [e] at done
    contradiction

/-- Erase the function once, then evaluate its applications with the
    runtime interpreter. Only the answer needs to be decoded. -/
def run (p : Program a b) : a.Elem → b.Elem :=
  let f := p.term.erase
  fun x =>
    let h := p.apply_typed x.property.1
    let v := (Run.app f x.val.erase).eval (h.erased_normalizes .nil)
    (d.recover h v).val

theorem run_eq (p : Program a b) (x : a.Elem) : d.run p x = p.run x := by
  have h := p.apply_typed x.property.1
  let v := (app p.term x.val).erase.eval (h.erased_normalizes .nil)
  exact (d.recover h v).property.trans (p.run_eq (y := b.reduce _ h) (b.reduces h)).symm

theorem congruent {p q : Program a b} (h : Conv p.term.erase.embed q.term.erase.embed)
    (x : a.Elem) : p.run x = q.run x := by
  have e := h.map (.app · x.val.erase.embed) fun s => .app s (.refl _)
  have r := (p.runs x).erase.conv.symm.trans (e.trans (q.runs x).erase.conv)
  exact d.injective (Run.embed_inj (r.normal
    ((p.run x).property.1.erase_normal (p.run x).property.2)
    ((q.run x).property.1.erase_normal (q.run x).property.2)))

end Decoder
end Jihoo.Kan
