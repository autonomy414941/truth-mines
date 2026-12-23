module

public import TruthMines.ThermalPressure.Measurement
public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Spectral ensembles and measured marginals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- A finite thermal ensemble. Its eigenvectors live in the full Hilbert
space, so taking a finite set of columns never changes commutation of operators. -/
structure Ensemble (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (I : Type) [Fintype I] where
  e : I → H
  ortho : Orthonormal ℂ e
  u : I → ℝ
  nonneg : ∀ i, 0 ≤ u i
  total : ∑ i, u i ^ 2 = 1

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

/-- Distribution of the spectral labels. -/
def law : Law I where
  w i := R.u i ^ 2
  nonneg _ := sq_nonneg _
  total := R.total

/-- Mean squared column norm on the thermal state. -/
def mass (A : H →L[ℂ] H) : ℝ := ∑ i, R.u i ^ 2 * ‖A (R.e i)‖ ^ 2

theorem mass_nonneg (A : H →L[ℂ] H) : 0 ≤ R.mass A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Thermal expectation before taking a real part. -/
def average (A : H →L[ℂ] H) : ℂ :=
  ∑ i, (R.u i ^ 2 : ℝ) * ⟪R.e i, A (R.e i)⟫_ℂ

theorem average_sum (A : X → H →L[ℂ] H) :
    R.average (∑ x, A x) = ∑ x, R.average (A x) := by
  simp only [average, _root_.sum_apply, inner_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_smul (z : ℂ) (A : H →L[ℂ] H) :
    R.average (z • A) = z * R.average A := by
  simp only [average, smul_apply, inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_one : R.average 1 = 1 := by
  unfold average
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    R.ortho.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, ← Complex.ofReal_sum,
    R.total, Complex.ofReal_one]

open scoped ComplexOrder in
theorem average_real (x : X) : ((R.average (E.op x)).re : ℂ) = R.average (E.op x) := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  simp only [Complex.ofReal_im, average, Complex.im_sum, Complex.mul_im, zero_mul, add_zero]
  have he (i : I) := (Complex.nonneg_iff.mp ((E.positive x).inner_nonneg_right (R.e i))).2
  simp only [← he, mul_zero, Finset.sum_const_zero]

/-- The one-sided distribution of the measurement. -/
def marginal : Law X where
  w x := (R.average (E.op x)).re
  nonneg x := by
    simp only [average, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      ((E.positive x).re_inner_nonneg_right (R.e i))
  total := by
    rw [← Complex.re_sum, ← R.average_sum, E.total, R.average_one, Complex.one_re]

theorem marginal_cast (x : X) : ((R.marginal E).w x : ℂ) = R.average (E.op x) :=
  R.average_real E x

theorem marginal_joint (F : Measurement H Y) [CompleteSpace H]
    (hc : ∀ x y, Commute (E.op x) (F.op y)) (x : X) :
    ∑ y, (R.marginal (E.joint F hc)).w (x,y) = (R.marginal E).w x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [R.marginal_cast, ← R.average_sum, E.joint_sum F hc]

end Ensemble

end TruthMines.ThermalPressure
