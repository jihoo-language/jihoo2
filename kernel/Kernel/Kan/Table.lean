import Kernel.Kan.Space

/-! Keep table data separate from lookup. Storing just the extensionally
    equal function allows the compiler to move evaluation into each call. -/
namespace Jihoo.Kan

structure Table (α : Type) where
  Data : Type → Type
  build : {β : Type} → (α → β) → Data β
  read : {β : Type} → Data β → α → β
  correct : ∀ {β : Type} (f : α → β) (x : α), read (build f) x = f x

namespace Table
variable {α β : Type}

/-- Use the original function when there is no tabulation strategy. -/
def direct : Table α where
  Data β := α → β
  build f := f
  read f := f
  correct _ _ := rfl

def bool : Table Bool where
  Data β := β × β
  build f := (f false, f true)
  read t b := if b then t.2 else t.1
  correct _ b := by cases b <;> rfl

def prod (a : Table α) (b : Table β) : Table (α × β) where
  -- A counterexample in an early row can leave the rest unforced.
  Data γ := a.Data (Thunk (b.Data γ))
  build f := a.build fun x => Thunk.mk fun _ => b.build fun y => f (x,y)
  read t p := b.read (a.read t p.1).get p.2
  correct f p := by rw [a.correct,Thunk.get]; exact b.correct _ _

def reindex (a : Table α) (e : Iso β α) : Table β where
  Data := a.Data
  build f := a.build fun x => f (e.invFun x)
  read t y := a.read t (e.toFun y)
  correct f x := by rw [a.correct,e.left]

end Table
end Jihoo.Kan
