module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
import TruthMines.Results.FiniteDimensionalRotationStability.QuarticPlanes
import TruthMines.Results.FiniteDimensionalRotationStability.TensorPowers

/-!
# Proofs for Finite-Dimensional Stability of Rotations (Quartic Obstruction)
-/

namespace TruthMines.Results.FiniteDimensionalRotationStability

public theorem quarticPlaneIsometryExtensionObstruction :
    Claim.quarticPlaneIsometryExtensionObstruction := fun _ _ =>
  ⟨evenPlane_injective, oddPlane_injective, norm_oddPlane_eq_norm_evenPlane,
    extension_opNorm_pow_four_ge, not_exists_contractive_extension⟩

public theorem quarticTensorPowerExtensionGrowth :
    Claim.quarticTensorPowerExtensionGrowth :=
  fun _ _ h T hT => tensor_extension_opNorm_pow_four_ge h T hT

end TruthMines.Results.FiniteDimensionalRotationStability
