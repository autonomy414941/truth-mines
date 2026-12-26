module

public import TruthMines.Results.SphericalSlicing.BellDifference
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A uniform Zygmund estimate

For a bounded function A with |y A(y)| ≤ 2 the signed Gaussian
dilates t φ(t y) have second differences of order h against A.
Combining the small and large frequency estimates before integrating
eliminates the logarithmic loss.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

local notation "φ" => gaussianPDFReal 0 1

def dilation (t y : ℝ) := t * φ (t*y)

def transform (A : ℝ → ℝ) (t : ℝ) := ∫ y, dilation t y * A y

private lemma dilate_eq (t h y : ℝ) :
    y * delta 2 h (fun u => dilation u y) t = delta 2 (h*y) psi (t*y) := by
  simp only [delta, psi, dilation, add_mul]
  ring

private lemma pointwise {A : ℝ → ℝ} (ha : ∀ y, |y*A y| ≤ 2) (t h y : ℝ) :
    |delta 2 h (fun u => dilation u y) t * A y| ≤
      160 * h^2 * (1+(h*y)^2)⁻¹ := by
  by_cases hy : y = 0
  · simp only [hy, delta, dilation, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      inv_one, mul_one]
    rw [show t*φ 0 - (t+h)*φ 0 - ((t+h)*φ 0 - (t+h+h)*φ 0) = 0 by ring,
      zero_mul, abs_zero]
    positivity
  let d := delta 2 h (fun u => dilation u y) t
  have he : |d * A y| * y^2 = |delta 2 (h*y) psi (t*y)| * |y*A y| := by
    rw [← dilate_eq, ← abs_mul, ← abs_of_nonneg (sq_nonneg y), ← abs_mul]
    congr 1
    unfold d
    ring
  have h1 : |d * A y| ≤ 32*h^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hy)
    rw [he]
    exact (mul_le_mul (psi_difference ..) (ha y) (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  have h2 : |d * A y| * y^2 ≤ 128 := by
    rw [he]
    exact (mul_le_mul (delta_bound psi_bound 2 (h*y) (t*y)) (ha y)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change |d * A y| * _ ≤ _
  linarith only [h1, mul_le_mul_of_nonneg_right h2 (sq_nonneg h)]

private lemma integrable_dilation {A : ℝ → ℝ} (hm : Measurable A) (hb : ∀ y, |A y| ≤ 2)
    (t : ℝ) : Integrable (fun y => dilation t y * A y) := by
  by_cases ht : t = 0
  · simp [ht, dilation]
  have hi := ((integrable_comp_mul_left_iff _ ht).mpr (integrable_gaussianPDFReal 0 1)).const_mul t
  exact hi.mul_bdd hm.aestronglyMeasurable (c := 2)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb _)

theorem second_transform {A : ℝ → ℝ} (hm : Measurable A) (hb : ∀ y, |A y| ≤ 2)
    (ha : ∀ y, |y*A y| ≤ 2) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |delta 2 h (transform A) t| ≤ (160*π) * h := by
  have hi := integrable_dilation hm hb
  have he : delta 2 h (transform A) t =
      ∫ y, delta 2 h (fun u => dilation u y) t * A y := by
    simp only [delta, transform, sub_mul]
    have hs (u : ℝ) : Integrable (fun y => dilation u y * A y - dilation (u+h) y * A y) :=
      (hi _).sub (hi _)
    rw [integral_sub (hs _) (hs _), integral_sub (hi _) (hi _), integral_sub (hi _) (hi _)]
  rw [he, ← Real.norm_eq_abs]
  have hj := ((integrable_comp_mul_left_iff _ hh.ne').mpr integrable_inv_one_add_sq).const_mul
    (160*h^2)
  refine (norm_integral_le_of_norm_le hj (ae_of_all _ fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact pointwise ha t h y
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => (1+x^2)⁻¹),
      integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hh), smul_eq_mul]
    exact le_of_eq (by field_simp)

end TruthMines.SphericalSlicing.Sharp
