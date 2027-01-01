module

public import Mathlib.Analysis.Complex.Basic

/-!
# Real components of complex scalar multiplication

The shared scalar decomposition used in the Hermitian and Dolbeault
constructions. This lower-level identity needs neither a torus nor a
differential form.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.DerivativeTypes

variable {E : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Decompose complex scalar multiplication into two real components. -/
public theorem complex_smul_components (c : ℂ) (z : E) :
    c • z = c.re • z + c.im • (Complex.I • z) := by
  calc
    _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • z :=
      congrArg (fun d : ℂ => d • z) (Complex.re_add_im c).symm
    _ = _ := by
      rw [add_smul, mul_smul]
      have hr : (c.re : ℂ) • z = c.re • z := algebraMap_smul ℂ c.re z
      have hi : (c.im : ℂ) • (Complex.I • z) = c.im • (Complex.I • z) :=
        algebraMap_smul ℂ c.im (Complex.I • z)
      rw [hr, hi]

end TruthMines.Core.AlgebraicGeometry.Hodge.DerivativeTypes
