module

public import TruthMines.Results.WilsonThermalResponse.Ratios

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

open Finset Real

namespace Frame

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def mix (P : ι → ι → ℝ) (b : ι → E) (i : ι) : E := ∑ j, P i j • b j

def square (b : ι → E) : ℝ := ∑ i, ‖b i‖ ^ 2

def allCost (Q : ι → E →ₗ[ℝ] E) (b : ι → E) : ℝ :=
  ∑ i, ∑ j, ‖Q i (b j)‖ ^ 2

private theorem row (P : ι → ι → ℝ) (b : ι → E) (i : ι) :
    ‖mix P b i‖ ^ 2 ≤ (∑ j, P i j ^ 2) * (∑ j, ‖b j‖ ^ 2) := by
  unfold mix
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun j => |P i j|) (fun j => ‖b j‖)

theorem mixedCost (P : ι → ι → ℝ) (Q : ι → E →ₗ[ℝ] E) (b : ι → E) {d : ℝ}
    (h : ∀ i, ∑ j, P i j ^ 2 ≤ d) :
    square (fun i => Q i (mix P b i)) ≤ d * allCost Q b := by
  unfold square allCost
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    have he : Q i (mix P b i) = mix P (fun j => Q i (b j)) i := by
      simp [mix]
    simp only [he]
    apply le_trans (row _ _ _)
    exact mul_le_mul_of_nonneg_right (h i) (sum_nonneg fun _ _ => sq_nonneg _)

omit [NormedSpace ℝ E] in
private theorem root_triangle (a b : ι → E) :
    √(square (a + b)) ≤ √(square a) + √(square b) := by
  have h₁ : 0 ≤ square a := sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ square b := sum_nonneg fun _ _ => sq_nonneg _
  have h₃ : ∑ i, ‖a i‖ * ‖b i‖ ≤ √(square a) * √(square b) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖b i‖)
    rw [← sqrt_mul h₁, le_sqrt (by positivity) (mul_nonneg h₁ h₂)]
    exact h
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt h₁, sq_sqrt h₂]
  have ht : square (a+b) ≤ square a + 2 * (∑ i, ‖a i‖ * ‖b i‖) + square b := by
    unfold square
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.add_apply]
    convert pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a i) (b i)) 2 using 1
    ring
  linarith only [h₃, ht]

/-- Spatial approximation costs the diagonal conditional fluctuations up to
the row norm times the total cost of single-link fluctuations. -/
theorem oscillation (P : ι → ι → ℝ) (Q : ι → E →ₗ[ℝ] E) (b : ι → E) {d : ℝ}
    (hQ : ∀ i x, ‖Q i x‖ ≤ ‖x‖) (hP : ∀ i, ∑ j, P i j ^ 2 ≤ d) :
    √(square (fun i => Q i (b i))) - √(d * allCost Q b) ≤ √(square (b - mix P b)) := by
  let a := fun i => Q i ((b - mix P b) i)
  let c := fun i => Q i (mix P b i)
  have h₁ : square a ≤ square (b - mix P b) :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hQ i _) _
  have h₂ : a + c = fun i => Q i (b i) := by
    funext i
    simp [a, c]
  rw [sub_le_iff_le_add, ← h₂]
  exact le_trans (root_triangle a c) (add_le_add (sqrt_le_sqrt h₁)
    (sqrt_le_sqrt (mixedCost P Q b hP)))

end Frame

end TruthMines.Results.WilsonThermalResponse
