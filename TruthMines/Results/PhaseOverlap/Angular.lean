module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
/-!
# The angular part of the projective kernel

In the orthonormal bisector coordinates of a and b the product of their
scalar projections is r²(c + cos(2θ))/2, where c is their inner product.
-/

@[expose] public section

open Set Real MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def angleFactor (c : ℝ) := √(1-c^2) + c * arcsin c

lemma asin_product (c : ℝ) : 0 ≤ c * arcsin c := by
  rcases le_total 0 c with h|h
  · exact mul_nonneg h (arcsin_nonneg.mpr h)
  exact mul_nonneg_of_nonpos_of_nonpos h (arcsin_nonpos.mpr h)

lemma angleFactor_nonnegative (c : ℝ) : 0 ≤ angleFactor c :=
  add_nonneg (sqrt_nonneg _) (asin_product c)

private lemma half_circle {c : ℝ} (hl : -1 ≤ c) (hu : c ≤ 1) :
    (∫ t in (0:ℝ)..π, |c + cos t|) = 2 * angleFactor c := by
  let a := arccos (-c)
  have he : cos a = -c := cos_arccos (by linarith) (by linarith)
  have hs : sin a = √(1 - c^2) := by rw [show a = _ from rfl, sin_arccos, neg_sq]
  have ha : a = π / 2 + arcsin c := by
    unfold a
    rw [arccos_neg, arccos_eq_pi_div_two_sub_arcsin]
    ring
  have h₀ : 0 ≤ a := arccos_nonneg _
  have h₁ : a ≤ π := arccos_le_pi _
  have hc : Continuous (fun t => |c + cos t|) := by fun_prop
  have hleft : (∫ t in (0:ℝ)..a, |c + cos t|) = ∫ t in (0:ℝ)..a, c + cos t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₀]
    intro t ht
    apply abs_of_nonneg
    linarith [cos_le_cos_of_nonneg_of_le_pi ht.1 h₁ ht.2]
  have hright : (∫ t in a..π, |c + cos t|) = ∫ t in a..π, -(c + cos t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₁]
    intro t ht
    apply abs_of_nonpos
    linarith [cos_le_cos_of_nonneg_of_le_pi h₀ ht.2 ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hleft, hright,
    intervalIntegral.integral_neg]
  simp only [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const, integral_cos,
    smul_eq_mul, sin_zero, sin_pi, hs, angleFactor]
  rw [ha]
  ring

private lemma circle {c : ℝ} (hl : -1 ≤ c) (hu : c ≤ 1) :
    (∫ t in -π..π, |c + cos (2 * t)|) = 4 * angleFactor c := by
  let f (t : ℝ) := |c + cos t|
  have hp : Function.Periodic f (2*π) := fun t => by unfold f; rw [cos_periodic t]
  have hi (a b) : IntervalIntegrable f volume a b := (by unfold f; fun_prop :
    Continuous f).intervalIntegrable a b
  have hm : (∫ t in -π..π, f t) = 4 * angleFactor c := by
    have hu' : (∫ t in -π..(0:ℝ), f t) = ∫ t in (0:ℝ)..π, f t := by
      simpa only [neg_zero, f, cos_neg] using
        (intervalIntegral.integral_comp_neg (a := 0) (b := π) f).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), hu']
    unfold f
    rw [half_circle hl hu]
    ring
  have h₀ : (∫ t in 2*(-π)..(0:ℝ), f t) = 4 * angleFactor c := by
    have h := hp.intervalIntegral_add_eq (2*(-π)) (-π)
    rw [show 2*(-π)+2*π = 0 by ring, show -π+2*π = π by ring, hm] at h
    exact h
  have h₁ : (∫ t in (0:ℝ)..2*π, f t) = 4 * angleFactor c := by
    have h := hp.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π+2*π = π by ring, hm] at h
    exact h
  change (∫ t in -π..π, f (2*t)) = _
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), h₀, h₁, smul_eq_mul]
  ring

lemma angular_integral {c : ℝ} (hl : -1 ≤ c) (hu : c ≤ 1) :
    (∫⁻ t in Ioo (-π) π, ENNReal.ofReal |c + cos (2*t)|) =
      ENNReal.ofReal (4 * angleFactor c) := by
  rw [← circle hl hu, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous (fun t => |c + cos (2*t)|)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      (ae_of_all _ fun _ => abs_nonneg _)]

end TruthMines.PhaseOverlap
