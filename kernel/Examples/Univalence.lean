import Audit.Quote
import Kernel.Higher.Univalence

/-! The certificate is deliberately separate from the executable.
The Lean kernel reduces the checker on the quoted terms. Its statement
is independent of the file reader and the quotation procedure. -/
namespace Jihoo.Examples.Higher
open Jihoo.Higher Univalence

private def library : List Defn × Nat := univalenceProofTerms%

set_option maxRecDepth 42000 in
set_option maxHeartbeats 8000000 in
theorem univalence : ∃ (W : World) (k : Nat), W.Valid ∧ W.shapes = #[] ∧ W.signatures = #[] ∧
    ∀ u, Checks W {} (.ref k [u]) (principle u) ∧
      Checks W {} (action (.ref k [u])) (actionType u) ∧
      Checks W {} transport (actionType u) ∧
      Jihoo.Higher.Conv W (action (.ref k [u])) transport := by
  obtain ⟨W,h⟩ := exists_of_ok library.1 library.2 (by decide +kernel)
  exact ⟨W,library.2,h.valid,h.noShapes,h.noFamilies,
    fun u => ⟨h.proved u,h.forward u,h.expected u,h.computes u⟩⟩

end Jihoo.Examples.Higher
