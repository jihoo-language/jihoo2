/-! Keep the proof library available to a standalone executable.
Lake tracks its source as an input to this module. -/
namespace Jihoo.Higher
def librarySource := include_str "lib/Univalence.sexp"
end Jihoo.Higher
