module

public import TruthMines.Results.BinaryQFanoAlphaBounds.Statement
import TruthMines.Results.BinaryQFanoAlphaBounds.NonSpanningAndMainBounds
import TruthMines.Results.BinaryQFanoAlphaBounds.ExtremalSections

/-!
# Solution for Hyperplane Sections and `α`-Points of Binary `q`-Fano Designs
-/

set_option autoImplicit false

namespace TruthMines.Results.BinaryQFanoAlphaBounds

public theorem hyperplaneSectionNonFocal44AndBetaFlat19Bound.{u} :
    Claim.hyperplaneSectionNonFocal44AndBetaFlat19Bound.{u} :=
  ⟨fun _ _ _ _ _ 𝒦 =>
    ⟨card_nonFocalPoints_ge_44 𝒦,
     card_betaFlats_le_19 𝒦,
     card_nonBetaFlats_ge_44 𝒦⟩,
   fun _ _ _ _ _ 𝒦 hns =>
    ⟨card_nonFocalPoints_ge_45_of_span_ne_top 𝒦 hns,
     card_betaFlats_le_18_of_span_ne_top 𝒦 hns⟩,
   ⟨witness48HyperplaneSection,
    witness48HyperplaneSection_betaFlats_and_nonFocalPoints.1,
    witness48HyperplaneSection_betaFlats_and_nonFocalPoints.2⟩⟩

public theorem binaryQFanoAlpha35AndNonAlpha92Bound.{u} :
    Claim.binaryQFanoAlpha35AndNonAlpha92Bound.{u} :=
  fun _ _ _ _ _ 𝒟 =>
    ⟨fun _H hH =>
      ⟨card_nonAlphaPoints_inter_hyperplane_ge_44 𝒟 hH,
       card_alphaPoints_inter_hyperplane_le_19 𝒟 hH⟩,
     card_nonAlphaPoints_ge_92 𝒟,
     card_alphaPoints_le_35 𝒟,
     card_nonDesignBetaFlats_ge_1863 𝒟,
     card_designBetaFlats_le_804 𝒟⟩

public theorem no16BetaFlatsOfStarBounds :
    Claim.no16BetaFlatsOfStarBounds :=
  no_16_beta_flats_of_starBounds

public theorem globalBoundsOfStarBounds.{u} :
    Claim.globalBoundsOfStarBounds.{u} :=
  fun _ _ _ _ _ 𝒟 cert => global_bounds_of_starBounds 𝒟 cert

end TruthMines.Results.BinaryQFanoAlphaBounds
