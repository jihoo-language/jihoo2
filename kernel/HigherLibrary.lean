/-! Keep the proof library available to a standalone executable.
Lake tracks its source as an input to this module. -/
namespace Jihoo.Higher
def librarySource := include_str "lib/Univalence.sexp"
def inductionSource := include_str "lib/Induction.sexp"
def fiberSource := include_str "lib/Fibers.sexp"
def structureSource := include_str "lib/Structures.sexp"
def equivSource := include_str "lib/Equivalences.sexp"
def hitSource := include_str "lib/HIT.sexp"
def setSource := include_str "lib/Sets.sexp"
def natSource := include_str "lib/Naturals.sexp"
def bagSource := include_str "lib/Bags.sexp"
def universalSource := include_str "lib/Universal.sexp"
end Jihoo.Higher
