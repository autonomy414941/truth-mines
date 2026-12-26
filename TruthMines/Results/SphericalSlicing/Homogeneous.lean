module

public import TruthMines.Results.SphericalSlicing.OddEstimate
public import TruthMines.Results.SphericalSlicing.Transport

/-!
# Homogeneous extension of spherical tests
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℝ E]

local notation "η" => NormedSpace.normalize

def extendUnit (f : E → ℝ) (x : E) := ‖x‖ * f (η x)

@[simp] lemma extend_zero (f : E → ℝ) : extendUnit f 0 = 0 := by simp [extendUnit]

lemma extend_unit (f : E → ℝ) {x : E} (hx : ‖x‖ = 1) : extendUnit f x = f x := by
  simp [extendUnit, NormedSpace.normalize, hx]

lemma extend_bound {f : E → ℝ} {B : ℝ} (hb : ∀ x, ‖x‖ = 1 → |f x| ≤ B) (x : E) :
    |extendUnit f x| ≤ B * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [extendUnit, abs_mul, abs_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _ (NormedSpace.norm_normalize hx)) (norm_nonneg _)

lemma extend_hom {f : E → ℝ} (ho : ∀ x, f (-x) = -f x) (c : ℝ) (x : E) :
    extendUnit f (c • x) = c * extendUnit f x := by
  rcases lt_trichotomy c 0 with h|rfl|h
  · have H : η (c • x) = -η x := by
      rw [show c • x = (-c) • (-x) by simp, NormedSpace.normalize_smul_of_pos (neg_pos.mpr h)]
      simp [NormedSpace.normalize]
    rw [extendUnit, H, ho, norm_smul, Real.norm_eq_abs, abs_of_neg h, extendUnit]
    ring
  · simp
  · rw [extendUnit, NormedSpace.normalize_smul_of_pos h, norm_smul, Real.norm_eq_abs,
      abs_of_pos h, extendUnit, mul_assoc]

lemma unit_dist {x y : E} (hy : y ≠ 0) : ‖x‖ * ‖η x - η y‖ ≤ 2 * ‖x-y‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul, smul_sub,
    NormedSpace.norm_smul_normalize]
  refine (norm_sub_le_norm_sub_add_norm_sub x y _).trans ?_
  have h : ‖y - ‖x‖ • η y‖ = |‖y‖-‖x‖| := by
    conv_lhs => arg 1; lhs; rw [← NormedSpace.norm_smul_normalize y]
    rw [← sub_smul, norm_smul, NormedSpace.norm_normalize hy, mul_one, Real.norm_eq_abs]
  rw [h, abs_sub_comm, two_mul]
  exact add_le_add_right (abs_norm_sub_norm_le x y) _

lemma extend_lip {f : E → ℝ} {B L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x, ‖x‖ = 1 → |f x| ≤ B)
    (hl : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → |f x - f y| ≤ L * ‖x-y‖) (x y : E) :
    |extendUnit f x - extendUnit f y| ≤ (B+2*L) * ‖x-y‖ := by
  have H (z : E) : |extendUnit f z| ≤ (B+2*L)*‖z‖ :=
    (extend_bound hb z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  by_cases hx : x = 0
  · simpa [hx] using H y
  by_cases hy : y = 0
  · simpa [hy] using H x
  have hx' := NormedSpace.norm_normalize hx
  have hy' := NormedSpace.norm_normalize hy
  rw [extendUnit, extendUnit, show ‖x‖ * f (η x) - ‖y‖ * f (η y) =
    (‖x‖-‖y‖)*f (η y) + ‖x‖*(f (η x) - f (η y)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_norm]
  have h1 := mul_le_mul (abs_norm_sub_norm_le x y) (hb _ hy') (abs_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (hl _ _ hx' hy') (norm_nonneg x)
  have h3 := mul_le_mul_of_nonneg_left (unit_dist (x := x) hy) hL
  linarith only [h1,h2,h3]

end TruthMines.SphericalSlicing
