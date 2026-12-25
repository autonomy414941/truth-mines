module

public import TruthMines.Results.Conway99Graph.Statement
import TruthMines.Results.Conway99Graph.TrianglePartition

set_option autoImplicit false

namespace TruthMines.Results.Conway99Graph

open scoped Matrix

public theorem conway99TrianglePartitionPartialPairs_proved :
    Claim.conway99TrianglePartitionPartialPairs_proved :=
  fun _ _ _ _ _ hG T =>
    ⟨T.card_pureTriangles_le_21 hG,
     T.card_activeTriangles_ge_12 hG,
     T.partialPairCount_ge_27 hG⟩

public theorem conway99PureTriangleCubicSurfaceObstruction_proved :
    Claim.conway99PureTriangleCubicSurfaceObstruction_proved := by
  intro I₀ S _ _ _ _ H₀ _ m W₀ U hrows hdim6 hWW
  refine ⟨fun hdim5 => pure_gram_card_le_15_of_rank_le_5 H₀ W₀ U hrows hdim5 hWW,
    pure_gram_embeds_in_cubicSurface H₀ W₀ U hrows hdim6 hWW, ?_⟩
  intro C₀ hC_bin hAC
  obtain ⟨f, hf⟩ := pure_gram_embeds_in_cubicSurface H₀ W₀ U hrows hdim6 hWW
  exact pure_binary_factorization_card_le_21 H₀ f hf C₀ hC_bin hAC

public theorem conway99LocalAndSecondNeighborhoodStructure_proved :
    Claim.conway99LocalAndSecondNeighborhoodStructure_proved :=
  fun _ _ _ _ _ hG =>
    ⟨isRegularOfDegree_14 hG,
     card_edgeFinset_eq_693 hG,
     card_triangles_eq_231 hG,
     fun v₀ =>
       ⟨card_secondNeighborhood hG v₀,
        (secondNeighborhood_bij_nonBladePairs hG v₀).1,
        (secondNeighborhood_bij_nonBladePairs hG v₀).2,
        fun w hw => secondNeighborhood_internal_degree hG v₀ w hw⟩⟩

end TruthMines.Results.Conway99Graph
