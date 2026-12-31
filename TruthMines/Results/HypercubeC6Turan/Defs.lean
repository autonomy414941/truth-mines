module

public import TruthMines.Results.HypercubeC6Turan.Statement.Defs
public import TruthMines.Core.Combinatorics.Hypercube.Subcube

/-! Pullback preserves the C₆-free condition. -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

open TruthMines.Core.Combinatorics.Hypercube

/-- Pulling back a C₆-free subgraph along an oriented subcube preserves C₆-freeness. -/
theorem pullback_isC6Free {k n : ℕ} {G : SimpleGraph (QVert n)}
    (hG : IsC6Free G) (E : OrientedSubcube k n) :
    IsC6Free (E.pullback G) := by
  refine ⟨pullback_le_hypercube E hG.1, ?_⟩
  rintro ⟨f, hf⟩
  exact hG.2 ⟨f.trans ⟨E.vertex, E.vertex_injective⟩, fun idx => hf idx⟩

end TruthMines.Results.HypercubeC6Turan
