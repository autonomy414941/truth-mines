module

public import TruthMines.Results.CartanHadamardPinchedTotalCurvature.Statement
import TruthMines.Results.CartanHadamardPinchedTotalCurvature.AlgebraicCurvatureAndPinchedPfaffian
import TruthMines.Results.CartanHadamardPinchedTotalCurvature.NewtonTransformsAndFiveDimPinching

/-!
# Proofs for Pinched Total Curvature and the Four-Dimensional Pfaffian

Proves all three headline claims in
`TruthMines.Results.CartanHadamardPinchedTotalCurvature.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.Results.CartanHadamardPinchedTotalCurvature

public theorem constructiveAllDimPinchedCurvaturePolarizationBounds_proved :
    Claim.constructiveAllDimPinchedCurvaturePolarizationBounds_proved :=
  ⟨fun _ R _ _ _ _ _ hlam hR hx hy hz hw =>
    explicit_pinched_deviation_entry_bound R hlam hR hx hy hz hw,
   fun _ R _ _ _ _ _ hB hR hx hy hz hw =>
    explicit_nonpos_pinched_entry_bound R hB hR hx hy hz hw⟩

public theorem sharpPinchedFourDimSingerThorpePfaffianBound_proved :
    Claim.sharpPinchedFourDimSingerThorpePfaffianBound_proved :=
  ⟨fun R _ hR => sharp_pinched_fourDim_pfaffian_bound R hR,
   fun R _ hlam hsc => sharp_pinched_fourDim_pfaffian_strict_improvement R hlam hsc,
   fourDimPfaffian_constCurvature⟩

public theorem improvedFiveDimPinchedTotalCurvatureThreshold_proved :
    Claim.improvedFiveDimPinchedTotalCurvatureThreshold_proved :=
  ⟨fiveDimPinchingThresholdStar_lt_rational,
   rational_lt_ghomiFiveDimPinchingThreshold,
   fun R _ _ _ hnn hle hR hH => fiveDim_coupled_pfaffian_ricci_bound R hnn hle hR hH,
   fun _ _ M hlb hle => fiveDim_total_curvature_pinched_theorem hlb hle M,
   fun _ M hpos => (fiveDim_strict_excess_below_ghomi_threshold M hpos).2.2⟩

end TruthMines.Results.CartanHadamardPinchedTotalCurvature
