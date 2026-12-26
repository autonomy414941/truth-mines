module
public import TruthMines.Results.WilsonAdjointEdge.Statement
import TruthMines.Results.WilsonAdjointEdge.UpperLimit

/-! The sharp lower-edge asymptotic for the adjoint Wilson Laplacian. -/

open Filter
open scoped Topology

namespace TruthMines.Results.WilsonAdjointEdge

open _root_.TruthMines.Results.WilsonAdjointEdge.Lattice

public theorem adjointEdge : Claim.adjointEdge := by
  refine ⟨ballConstant_pos, ?_⟩
  intro B L β E hb he he' hl
  have hp : ∀ᶠ j in atTop, 0 < density (L j) (β j) (E j) :=
    (eventual_lower hb he he' hl (sub_one_lt (-3*ballConstant))).mono fun _ h => h.1
  refine ⟨hp,tendsto_order.mpr ⟨?_,?_⟩⟩
  · exact fun _ ha => (eventual_lower hb he he' hl ha).mono fun _ h => h.2
  · exact fun _ ha => eventual_upper hb he he' hl hp ha

end TruthMines.Results.WilsonAdjointEdge
