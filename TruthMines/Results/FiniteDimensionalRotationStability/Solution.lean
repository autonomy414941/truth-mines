module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
import TruthMines.Results.FiniteDimensionalRotationStability.QuarticPlanes
import TruthMines.Results.FiniteDimensionalRotationStability.TensorPowers
import TruthMines.Results.FiniteDimensionalRotationStability.OrbitDefect
import TruthMines.Results.FiniteDimensionalRotationStability.WeightedTransport
import TruthMines.Results.FiniteDimensionalRotationStability.PlotkinRudinExtension

/-!
# Proofs for Finite-Dimensional Stability of Rotations (Problem 5.1)

Every public theorem in this file corresponds 1-to-1 with a `Claim.*` declaration in
`TruthMines.Results.FiniteDimensionalRotationStability.Statement`.
-/

namespace TruthMines.Results.FiniteDimensionalRotationStability

public theorem quarticPlaneIsometryExtensionObstruction :
    Claim.quarticPlaneIsometryExtensionObstruction := fun _ _ =>
  ⟨evenPlane_injective, oddPlane_injective, norm_oddPlane_eq_norm_evenPlane,
    extension_opNorm_pow_four_ge, not_exists_contractive_extension⟩

public theorem quarticTensorPowerExtensionGrowth :
    Claim.quarticTensorPowerExtensionGrowth :=
  fun _ _ h T hT => tensor_extension_opNorm_pow_four_ge h T hT

public theorem orbitDefect_banachMazur_bound :
    Claim.orbitDefect_banachMazur_bound :=
  orbitDefect_banachMazur_bound_proof

public theorem orbitDefect_banachMazur_sharp :
    Claim.orbitDefect_banachMazur_sharp :=
  orbitDefect_banachMazur_sharp_proof

public theorem lpSpace_unitVector_transport :
    Claim.lpSpace_unitVector_transport :=
  lpSpace_unitVector_transport_proof

public theorem lpSpace_subspace_isometry_extension_nonEven :
    Claim.lpSpace_subspace_isometry_extension_nonEven :=
  lpSpace_subspace_isometry_extension_nonEven_proof

public theorem problem51_asymptotic_transitivity_counterexample :
    Claim.problem51_asymptotic_transitivity_counterexample :=
  problem51_asymptotic_transitivity_counterexample_proof

end TruthMines.Results.FiniteDimensionalRotationStability
