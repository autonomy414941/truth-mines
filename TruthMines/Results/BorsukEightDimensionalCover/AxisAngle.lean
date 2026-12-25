module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Angle estimate in a coordinate cone

Reflection in the distinguished coordinate axis gives a sharp two-vector
estimate from the separate bounds on the squared lengths of the tails.
-/

@[expose] public section

namespace TruthMines.Results.BorsukEightDimensionalCover

open scoped RealInnerProductSpace

private abbrev Horizontal := EuclideanSpace ℝ (Fin 7)

private theorem axis_norm_sq (x : Horizontal) (i : Fin 7)
    (h : (∑ k ∈ Finset.univ.erase i, (x k)^2) ≤ (706/625 : ℝ) * (x i)^2) :
    ‖x‖^2 ≤ (1331/625 : ℝ) * (x i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith

/-- Two vectors of the same coordinate cone make an angle with cosine at least
`-61/1000`, including vectors on its boundary. -/
theorem axis_angle (x y : EuclideanSpace ℝ (Fin 7)) (i : Fin 7)
    (hx : (∑ k ∈ Finset.univ.erase i, (x k)^2) ≤ (706/625 : ℝ) * (x i)^2)
    (hy : (∑ k ∈ Finset.univ.erase i, (y k)^2) ≤ (706/625 : ℝ) * (y i)^2)
    (hxy : 0 ≤ x i * y i) :
    -(61/1000 : ℝ) * ‖x‖ * ‖y‖ ≤ inner ℝ x y := by
  let z : Horizontal := WithLp.toLp 2 (fun j => if j = i then x j else -x j)
  have hz : ‖z‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change (if j = i then x j else -x j)^2 = _
    split_ifs <;> ring
  have hz' : z + x = EuclideanSpace.single i (2 * x i) := by
    ext j
    by_cases h : j = i <;> simp [z, h, two_mul]
  have hinner : inner ℝ z y + inner ℝ x y = 2 * (x i * y i) := by
    rw [← inner_add_left, hz', EuclideanSpace.inner_single_left]
    simp [mul_assoc]
  have hprod : ‖x‖ * ‖y‖ ≤ (1331/625 : ℝ) * (x i * y i) := by
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (by norm_num) hxy)).mp
    have h := mul_le_mul (axis_norm_sq x i hx) (axis_norm_sq y i hy)
      (sq_nonneg ‖y‖) (mul_nonneg (by norm_num) (sq_nonneg (x i)))
    nlinarith only [h]
  have hcs := real_inner_le_norm z y
  rw [hz] at hcs
  nlinarith only [hinner, hcs, hprod, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

end TruthMines.Results.BorsukEightDimensionalCover
