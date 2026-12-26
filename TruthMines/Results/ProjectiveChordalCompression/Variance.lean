module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Finite weighted second moments on a real Hilbert space. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression
namespace Moments

open scoped BigOperators RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def mean (w : ι → ℝ) (x : ι → H) : H := ∑ i, w i • x i
def energy (w : ι → ℝ) (x : ι → H) : ℝ := ∑ i, w i * ‖x i‖ ^ 2
def cross (w : ι → ℝ) (x : ι → H) (v : κ → ℝ) (y : κ → H) : ℝ :=
  ∑ i, w i * ∑ j, v j * dist (x i) (y j) ^ 2

private theorem distance_moment (v : κ → ℝ) (hv : ∑ j, v j = 1) (a : H) (y : κ → H) :
    (∑ j, v j * dist a (y j) ^ 2) =
    ‖a‖ ^ 2 - 2 * ⟪a, mean v y⟫_ℝ + energy v y := by
  simp only [dist_eq_norm, norm_sub_sq_real, mean, energy, inner_sum, real_inner_smul_right]
  calc
    _ = (∑ j, v j) * ‖a‖ ^ 2 - 2 * (∑ j, v j * ⟪a, y j⟫_ℝ) +
        ∑ j, v j * ‖y j‖ ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hv, one_mul]

theorem cross_eq (w : ι → ℝ) (hw : ∑ i, w i = 1) (x : ι → H)
    (v : κ → ℝ) (hv : ∑ j, v j = 1) (y : κ → H) :
    cross w x v y = energy w x + energy v y - 2 * ⟪mean w x, mean v y⟫_ℝ := by
  simp only [cross, distance_moment v hv]
  calc
    _ = energy w x + (∑ i, w i) * energy v y -
        2 * ∑ i, w i * ⟪x i, mean v y⟫_ℝ := by
      unfold energy
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [hw, one_mul, mean, sum_inner, real_inner_smul_left]

theorem cross_mean_equal (w : ι → ℝ) (hw : ∑ i, w i = 1) (x : ι → H)
    (v : κ → ℝ) (hv : ∑ j, v j = 1) (y : κ → H) (h : mean w x = mean v y) :
    2 * cross w x v y = cross w x w x + cross v y v y := by
  rw [cross_eq w hw x v hv y, cross_eq w hw x w hw x, cross_eq v hv y v hv y, h]
  ring

theorem cross_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (v : κ → ℝ) (hv : ∀ j, 0 ≤ v j)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (x : ι → H) (y : κ → H) (x' : ι → G) (y' : κ → G)
    (h : ∀ i j, dist (x i) (y j) ≤ dist (x' i) (y' j)) :
    cross w x v y ≤ cross w x' v y' := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (sq_le_sq₀ dist_nonneg dist_nonneg |>.2 (h i j)) (hv j)

end Moments
end TruthMines.Results.ProjectiveChordalCompression
