module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisPoints

/-!
# Continuous cohomological descent for nonsingular Weierstrass points

The integral coefficient module is the actual geometric point group
of a Weierstrass curve over a number field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TruthMines.Core.NumberTheory.Transcendence

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Continuous inflation–restriction with the Weierstrass point module,
with injective inflation and exactness at the absolute cohomology. -/
theorem point_inflation_restriction (W : WeierstrassCurve K)
    (N : Subgroup (GK K)) [N.Normal] :
    Function.Injective (ContinuousCohomology.nativeInflation (pointRep W) N) ∧
    Function.Exact (ContinuousCohomology.nativeInflation (pointRep W) N)
      (ContinuousCohomology.nativeRestriction (pointRep W) N) :=
  ContinuousCohomology.native_inflation_restriction _ _ (locallyConstant_pointOrbit W)

end TruthMines.Core.NumberTheory.EllipticArithmetic
