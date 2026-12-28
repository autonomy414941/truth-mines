module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! # Short affine relations from approximate squared distances -/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {ι : Type*} [Fintype ι]
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem zero_sum_distances (v : ι → H) (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    ∑ i, ∑ j, x i * x j * dist (v i) (v j)^2 = -2 * ‖∑ i, x i • v i‖^2 := by
  have ih (i j : ι) :
      x i*x j*dist (v i) (v j)^2 =
      (x i*‖v i‖^2)*x j + x i*(x j*‖v j‖^2) -
        2*(x i*(x j*⟪v i,v j⟫_ℝ)) := by
    rw [dist_eq_norm, norm_sub_sq_real]; ring
  simp only [ih, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero,
    zero_add]
  rw [← Finset.sum_mul, hx, zero_mul, zero_sub, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  ring_nf
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [real_inner_comm (v j) (v i)]

theorem affine_energy_upper (u : ι → E) (v : ι → H) (x : ι → ℝ)
    (hx : ∑ i, x i = 0) {δ : ℝ}
    (hclose : ∀ i j, |dist (v i) (v j)^2 - dist (u i) (u j)^2| ≤ δ) :
    2 * ‖∑ i, x i • v i‖^2 - 2 * ‖∑ i, x i • u i‖^2 ≤ δ * (∑ i, |x i|)^2 := by
  classical
  have heq : ∑ i, ∑ j, x i*x j*(dist (u i) (u j)^2-dist (v i) (v j)^2) =
      2*‖∑ i, x i • v i‖^2 - 2*‖∑ i, x i • u i‖^2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [zero_sum_distances _ _ hx, zero_sum_distances _ _ hx]; ring
  rw [← heq]
  calc
    _ ≤ ∑ i, ∑ j, |x i| * |x j| * δ := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => calc
        _ ≤ |x i*x j*(dist (u i) (u j)^2-dist (v i) (v j)^2)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hclose i j) (by positivity)
    _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum]; ring

theorem short_affine_relation (u : ι → E) (v : ι → H) (x : ι → ℝ)
    (hx : ∑ i, x i = 0) (hu : ∑ i, x i • u i = 0)
    {δ : ℝ} (_hδ : 0 ≤ δ)
    (hclose : ∀ i j, |dist (v i) (v j)^2 - dist (u i) (u j)^2| ≤ δ) :
    2 * ‖∑ i, x i • v i‖^2 ≤ δ * (∑ i, |x i|)^2 := by
  simpa [hu] using affine_energy_upper u v x hx hclose

end TruthMines.Results.OptimalMatrixOrbitDimension
