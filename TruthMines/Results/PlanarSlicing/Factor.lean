module

public import TruthMines.Results.PlanarSlicing.Uniform

/-!
# An analytic factor for the regularized ridge kernel

For a fixed displacement a, vary the direction z around the unit circle.
The polynomial below is zero-free on the closed disk. Its squared modulus
on the boundary is the squared projection plus h². The same factor will
give a harmonic conjugate for the derivative of the ridge.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

open scoped ComplexConjugate

variable {h : ℝ} {a z : ℂ}

def radius (h : ℝ) (a : ℂ) := √(h^2 + ‖a‖^2)

def shift (h : ℝ) (a : ℂ) := radius h a + h

def factor (h : ℝ) (a z : ℂ) :=
  ((shift h a : ℂ)^2 + (z * conj a)^2) / ((2 * shift h a : ℝ) : ℂ)

lemma radius_pos (hh : 0 < h) (a : ℂ) : 0 < radius h a := by
  unfold radius
  positivity

lemma radius_sq (h : ℝ) (a : ℂ) : radius h a ^ 2 = h^2 + ‖a‖^2 := sq_sqrt (by positivity)

lemma le_radius (h : ℝ) (a : ℂ) : ‖a‖ ≤ radius h a :=
  Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr (by nlinarith)

lemma shift_pos (hh : 0 < h) (a : ℂ) : 0 < shift h a := add_pos (radius_pos hh a) hh

lemma shift_identity (h : ℝ) (a : ℂ) : (radius h a - h) * shift h a = ‖a‖^2 := by
  rw [shift, mul_comm, ← sq_sub_sq, radius_sq]
  ring

lemma factor_ne (hh : 0 < h) (a : ℂ) (hz : ‖z‖ ≤ 1) : factor h a z ≠ 0 := by
  have hs := shift_pos hh a
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  intro e
  have H := congrArg norm (eq_neg_of_add_eq_zero_left e)
  rw [norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, norm_mul, Complex.norm_conj] at H
  have hl : ‖z‖ * ‖a‖ < shift h a :=
    (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt ((le_radius _ _).trans_lt
      (lt_add_of_pos_right _ hh))
  exact (pow_lt_pow_left₀ hl (by positivity) (by decide : 2 ≠ 0)).ne H.symm

lemma factor_analytic (hh : 0 < h) (a : ℂ) : AnalyticOnNhd ℂ (factor h a) univ := by
  have hs := shift_pos hh a
  intro z _
  unfold factor
  fun_prop (disch := exact Complex.ofReal_ne_zero.mpr (by positivity))

lemma coordinate_sq (a : ℂ) (hz : ‖z‖ = 1) :
    ⟪a,z⟫^2 + (z * conj a).im^2 = ‖a‖^2 := by
  have H := Complex.normSq_eq_norm_sq (z * conj a)
  rw [Complex.normSq_apply, norm_mul, hz, Complex.norm_conj, one_mul] at H
  simpa only [Complex.inner, sq] using H

lemma factor_re (hh : 0 < h) (a : ℂ) (hz : ‖z‖ = 1) :
    (factor h a z).re = h + ⟪a,z⟫^2 / shift h a := by
  have hs := shift_pos hh a
  simp only [factor, Complex.div_ofReal_re, Complex.add_re, pow_two, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inner]
  field_simp
  have H := coordinate_sq a hz
  rw [Complex.inner, Complex.mul_re] at H
  unfold shift
  nlinarith [radius_sq h a]

lemma factor_im (hh : 0 < h) (a z : ℂ) :
    (factor h a z).im = ⟪a,z⟫ * (z * conj a).im / shift h a := by
  have hs := shift_pos hh a
  simp only [factor, Complex.div_ofReal_im, Complex.add_im, pow_two, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, zero_add, Complex.inner]
  field_simp
  ring

theorem factor_norm (hh : 0 < h) (a : ℂ) (hz : ‖z‖ = 1) :
    Complex.normSq (factor h a z) = h^2 + ⟪a,z⟫^2 := by
  have hs := shift_pos hh a
  rw [Complex.normSq_apply, factor_re hh a hz, factor_im hh]
  field_simp
  have H : ⟪a,z⟫^2 + (z * conj a).im^2 = (radius h a - h) * shift h a :=
    (coordinate_sq a hz).trans (shift_identity h a).symm
  unfold shift at *
  linear_combination ⟪a,z⟫^2 * H

end TruthMines.Results.PlanarSlicing
