module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Coherent
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move between coordinate quadratic forms and continuous linear maps without a dimension factor. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
public theorem mass (v : EuclideanSpace ℂ α) : ‖v‖^2 = vectorNormSq v.ofLp :=
  EuclideanSpace.norm_sq_eq v

public theorem form (H : Op α) (v : EuclideanSpace ℂ α) :
    (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H v⟫_ℂ).re = energy H v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]
  rfl

public theorem real_form {H : Op α} (h : H.IsHermitian) (v : EuclideanSpace ℂ α) :
    (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H v⟫_ℂ).im = 0 := by
  have he : star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H) = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H := by
    rw [← map_star, show star H = H from h.eq]
  rw [ContinuousLinearMap.star_eq_adjoint] at he
  have hs : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H).toLinearMap.IsSymmetric := by
    intro x y
    have hxy := ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H) y x
    rw [he] at hxy
    exact hxy
  exact hs.im_inner_self_apply v

public theorem norm_from_form {H : Op α} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ w, vectorNormSq (H *ᵥ w) ≤ δ^2 * vectorNormSq w) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) H‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mass, Matrix.ofLp_toEuclideanCLM, mul_pow, mass]
  exact h v.ofLp

public theorem comm_norm {A B : Op α} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ w, vectorNormSq ((A*B-B*A) *ᵥ w) ≤ δ^2 * vectorNormSq w) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) A * Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) B -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) B * Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) A‖ ≤ δ := by
  rw [← map_mul, ← map_mul, ← map_sub]
  exact norm_from_form hδ h

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
