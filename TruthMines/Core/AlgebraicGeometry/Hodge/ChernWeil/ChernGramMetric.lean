module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The native Hermitian Gram matrix of a split local frame

In a bundle frame, the inherited metric of a split embedding into a
finite complex trivial bundle has Gram matrix `Uᴴ * U`. A left
inverse for `U` forces this matrix to be invertible, so its inverse is
a legitimate smooth local coefficient of the Chern connection.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped ContDiff Matrix Matrix.Norms.Operator

noncomputable section

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ]

open scoped ComplexOrder in
/-- The Gram matrix of a split injection is a unit, including rank zero. -/
theorem gram_isUnit_of_leftInverse (U : Matrix ι κ ℂ) (V : Matrix κ ι ℂ)
    (h : V * U = 1) : IsUnit (Uᴴ * U) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  have h₀ : (Uᴴ * U).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hU := (Matrix.conjTranspose_mul_self_mulVec_eq_zero U (x - y)).mp h₀
  have hV := congrArg V.mulVec hU
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hV
  exact hV

/-- Hermitian transpose, as a real continuous linear map on finite matrices. -/
def matrixConjTransposeRealCLM :=
  (Matrix.conjTransposeLinearEquiv ι κ ℝ ℂ).toLinearMap.toContinuousLinearMap

/-- Multiplication of finite rectangular matrices as a real continuous bilinear map. -/
def matrixMulRealCLM :=
  (mulLinearMap (l := ι) (m := κ) (n := τ) (A := ℂ) ℝ).mkContinuous₂ 1
    (fun A B => by
      change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
      simpa only [one_mul] using Matrix.linfty_opNorm_mul A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {U : E → Matrix ι κ ℂ} {x : E}

omit [DecidableEq κ] in
/-- The Gram matrices of a real-smooth family of local frames are
real-smooth along that family. -/
theorem contDiffAt_gram (hU : ContDiffAt ℝ n U x) :
    ContDiffAt ℝ n (fun y => (U y)ᴴ * U y) x := by
  have hA := (matrixConjTransposeRealCLM (ι := ι) (κ := κ)).contDiff.contDiffAt.comp x hU
  have hM := (matrixMulRealCLM (ι := κ) (κ := ι) (τ := κ)).contDiff.contDiffAt.comp x hA
  exact hM.clm_apply hU

/-- The metric inverses needed for the Chern coefficient are smooth at
every point where the frame has a left inverse. -/
theorem contDiffAt_gram_inverse (hU : ContDiffAt ℝ n U x)
    (V : Matrix κ ι ℂ) (hV : V * U x = 1) :
    ContDiffAt ℝ n (fun y => ((U y)ᴴ * U y)⁻¹) x := by
  obtain ⟨g, hg⟩ := gram_isUnit_of_leftInverse (U x) V hV
  have hg' : ContDiffAt ℝ n Ring.inverse ((U x)ᴴ * U x) := hg ▸ contDiffAt_ringInverse ℝ g
  simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using
    hg'.comp x (contDiffAt_gram hU)

end
end TruthMines.Core.AlgebraicGeometry.Hodge
