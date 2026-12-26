module

public import TruthMines.Results.StanleyTreeChromaticFrontiers.Statement
import TruthMines.Results.StanleyTreeChromaticFrontiers.RootedProductPlethysm
import TruthMines.Results.StanleyTreeChromaticFrontiers.TruncatedForestLayers

set_option autoImplicit false

namespace TruthMines.Results.StanleyTreeChromaticFrontiers

public theorem universalRootedProductPlethysticCancellation_proved :
    Claim.universalRootedProductPlethysticCancellation_proved :=
  fun _ _ _ _ _ _ G₁ _ R r hR =>
    ⟨chromaticPowerSum_rootedProduct_eq_plethysm G₁ R r,
     chromaticPowerSum_rootedProduct_eq_iff hR r⟩

public theorem iteratedUniformLeafExtensionGlobalReconstruction_proved :
    Claim.iteratedUniformLeafExtensionGlobalReconstruction_proved :=
  ⟨fun _ _ _ _ G _ _ hH hq heq =>
     exists_tree_iso_uniformLeafExtension_of_chromaticPowerSum_eq G hH hq heq,
   fun _ _ d qs hqs G heq =>
     iteratedUniformLeafExtension_starGraph_reconstructible d qs hqs G heq,
   fun _ _ n qs hqs G heq =>
     iteratedUniformLeafExtension_pathGraph_reconstructible n qs hqs G heq⟩

public theorem stanleyConjectureImproperWhiskerDualEquivalence_proved :
    Claim.stanleyConjectureImproperWhiskerDualEquivalence_proved :=
  ⟨stanleyTreeConjecture_iff_global_simpleGraph_reconstruction,
   fun _ hm =>
     ⟨fun _ _ _ hT hn => not_isProperLeafAdjacent_whiskerExtension hT hn hm,
      stanleyTreeConjecture_iff_improperWhiskerClass hm⟩⟩

public theorem sporadicTruncatedForestLayerJumpsAboveHalfOrder_proved :
    Claim.sporadicTruncatedForestLayerJumpsAboveHalfOrder_proved :=
  ⟨exists_nonisomorphic_10_vertex_trees_matching_half_order_layers,
   exists_nonisomorphic_11_vertex_trees_matching_half_order_layers,
   exists_nonisomorphic_13_vertex_trees_matching_half_order_layers⟩

end TruthMines.Results.StanleyTreeChromaticFrontiers
