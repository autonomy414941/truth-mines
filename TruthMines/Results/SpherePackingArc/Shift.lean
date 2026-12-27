module

public import TruthMines.Results.SpherePackingArc.Control
import Mathlib.Tactic.LinearCombination

/-!
# Shifted Gaussian estimate

A tangent-line bound for the exponential suffices for the positive-definite
kernel inequality we need. The linear term sums to a squared norm.
-/

public section
open scoped RealInnerProductSpace
open Real
noncomputable section
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tangent (x y : E) (c : ℝ) :
    gauss c x * gauss c y + π * c * ⟪gauss c x • x, gauss c y • y⟫ ≤
    gauss (c / 2) x * gauss (c / 2) y * gauss (c / 2) (x - y) := by
  calc
    _ = gauss c x * gauss c y * (π * c * ⟪x,y⟫ + 1) := by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    _ ≤ gauss c x * gauss c y * Real.exp (π * c * ⟪x,y⟫) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_pos (gauss_pos _ _) (gauss_pos _ _)).le
    _ = _ := by
      unfold gauss
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
      congr 1
      ring

/-- The bound at a completely arbitrary center costs no cardinality factor. -/
lemma shifted (X : ι → E) (m : ℕ) {c : ℝ} (hc : 2 ≤ c) (p : E) :
    (∑ i, gauss c (X i - p)) ≤ 2 * control X m := by
  let v i := X i - p
  let g i := gauss c (v i)
  let u i := gauss (c / 2) (v i)
  have hc0 : 0 < c := by linarith
  have ht : 1 ≤ c / 2 := by linarith
  have h0 := control_pos X m
  have hE : energy X (c/2) u ≤ 2 * control X m * ∑ i, g i := by
    refine (energy_le X m (by linarith : 0 < c / 2) (u := u) (fun _ => (gauss_pos _ _).le)).trans ?_
    have hu : ∀ i, (u i)^2 = g i := by
      intro i
      dsimp [u, g]
      rw [gauss_sq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have h1 : ((c/2)⁻¹)^m ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
    simp_rw [hu]
    exact mul_le_mul_of_nonneg_right (by nlinarith)
      (Finset.sum_nonneg fun i _ => (gauss_pos _ _).le)
  have hL : (∑ i, g i)^2 + π * c * ‖∑ i, g i • v i‖ ^ 2 ≤ energy X (c/2) u := by
    rw [sq, Finset.sum_mul, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have e : X i - X j = v i - v j := (sub_sub_sub_cancel_right _ _ _).symm
    rw [e]
    exact tangent _ _ _
  change (∑ i, g i) ≤ _
  have hpos : 0 ≤ π * c * ‖∑ i, g i • v i‖ ^ 2 := by positivity
  nlinarith

end SpherePackingArc
