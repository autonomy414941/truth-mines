module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinson
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Index raising in a tangent basis for a nondegenerate metric
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.ChartMetricGram
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Fintype ι] [DecidableEq ι]
variable (g : PseudoRiemannianMetric I M) (p : M) (b : Module.Basis ι ℝ (TangentSpace I p))
def gram : Matrix ι ι ℝ := fun i j => g.form p (b i) (b j)

/-- The Gram matrix is Mathlib's matrix of the existing index-lowering map,
with the tangent basis for inputs and its genuine dual basis for outputs. -/
theorem gram_eq_toMatrix_flat :
    gram g p b = LinearMap.toMatrix b b.dualBasis (g.flat p) := by
  ext i j
  rw [LinearMap.toMatrix_apply, b.dualBasis_repr]
  exact g.symmetric p _ _

omit [DecidableEq ι] in
theorem gram_mul (v : TangentSpace I p) : (gram g p b) *ᵥ b.equivFun v =
    fun i => g.form p v (b i) := by
  classical
  rw [gram_eq_toMatrix_flat]
  change (LinearMap.toMatrix b b.dualBasis (g.flat p)) *ᵥ b.repr v = _
  rw [LinearMap.toMatrix_mulVec_repr]
  funext i
  rw [b.dualBasis_repr]
  rfl

theorem gram_unit : IsUnit (gram g p b) := by
  letI : FiniteDimensional ℝ E := by
    change Module.Finite ℝ (TangentSpace I p)
    exact Module.Finite.of_basis b
  rw [Matrix.isUnit_iff_isUnit_det,gram_eq_toMatrix_flat]
  exact (g.musical p).isUnit_det b b.dualBasis

/-- Raising the lowered components recovers all true tangent coordinates, without
assuming the determinant or an inverse matrix as extra data. -/
theorem raise_components (v : TangentSpace I p) :
    (gram g p b)⁻¹ *ᵥ (fun i => g.form p v (b i)) = b.equivFun v := by
  rw [←gram_mul g p b v, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_unit g p b)), Matrix.one_mulVec]

end TruthMines.Core.Geometry.Lorentzian.ChartMetricGram
