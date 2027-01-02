/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.PolynomialPowerApproximation
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Off-diagonal bounds for powers of self-adjoint operators

The polynomial proof of the Varopoulos--Carne bound in Lyons--Peres,
*Probability on Trees and Networks*, §13.2, Theorem 13.4. We retain the
operator-norm factor, not only the contraction version. Locality is
expressed by vanishing matrix coefficients of the lower powers.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Polynomial Finset
open scoped InnerProductSpace

namespace TruthMines.Core.Probability.CarneVaropoulos

open TruthMines.Core.Analysis.ChebyshevPower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Chebyshev approximant rescaled to the interval [−r,r]. -/
def rescaledApproximation (n d : ℕ) (r : ℝ) : ℝ[X] :=
  C (r^n) * (approximation n d).comp (C r⁻¹ * X)

private theorem rescaled_degree_le (n d : ℕ) (r : ℝ) :
    (rescaledApproximation n d r).natDegree ≤ d := by
  unfold rescaledApproximation
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_comp_le.trans ?_
  have h : (C r⁻¹ * (X : ℝ[X])).natDegree ≤ 1 := by
    exact natDegree_mul_le.trans (by simp)
  calc
    _ ≤ d * 1 := Nat.mul_le_mul (approximation_degree_le n d) h
    _ = _ := mul_one d

private theorem rescaled_error (n d : ℕ) {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    |(rescaledApproximation n d r).eval x - x^n| ≤ r^n * discardedMass n d := by
  have harg : |r⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  have hp : x^n = r^n * (r⁻¹*x)^n := by
    rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simp only [rescaledApproximation, eval_mul, eval_C, eval_comp, eval_X]
  rw [hp, ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg hr.le n)]
  exact mul_le_mul_of_nonneg_left (approximation_error_le_mass n d harg)
    (pow_nonneg hr.le n)

/-- Operator-norm error on any positive interval containing the spectrum,
using the actual polynomial functional calculus. -/
theorem norm_rescaledApproximation_error (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : 0 < r) (hAr : ‖A‖ ≤ r) (n d : ℕ) :
    ‖aeval A (rescaledApproximation n d r) - A^n‖ ≤ r^n * discardedMass n d := by
  have hc : 0 ≤ r^n * discardedMass n d :=
    mul_nonneg (pow_nonneg hr.le _) (discardedMass_nonneg _ _)
  rcases subsingleton_or_nontrivial H with h | h
  · have hz : aeval A (rescaledApproximation n d r) - A^n = 0 := Subsingleton.elim _ _
    simpa [hz] using hc
  have he : cfc (rescaledApproximation n d r - X^n).eval A =
      aeval A (rescaledApproximation n d r) - A^n := by
    rw [cfc_polynomial _ _ hA, map_sub, map_pow, aeval_X]
  rw [← he]
  apply norm_cfc_le hc
  intro x hx
  have hx' : |x| ≤ r := by
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem hx).trans hAr
  simpa only [eval_sub, eval_pow, eval_X, Real.norm_eq_abs] using
    rescaled_error n d hr hx'

/-- The original unscaled approximant on a self-adjoint contraction. -/
theorem norm_approximation_error_le_mass (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hAr : ‖A‖ ≤ 1) (n d : ℕ) :
    ‖aeval A (approximation n d) - A^n‖ ≤ discardedMass n d := by
  simpa [rescaledApproximation] using
    norm_rescaledApproximation_error A hA (r := 1) zero_lt_one hAr n d

omit [CompleteSpace H] in
private theorem inner_polynomial_eq_zero (A : H →L[ℂ] H) (u v : H) {d : ℕ}
    (hzero : ∀ j < d, ⟪u, (A^j) v⟫_ℂ = 0) (p : ℝ[X]) (hp : p.natDegree < d) :
    ⟪u, (aeval A p) v⟫_ℂ = 0 := by
  rw [aeval_eq_sum_range' hp A]
  simp only [_root_.sum_apply, smul_apply, inner_sum,
    inner_smul_right_eq_smul]
  refine sum_eq_zero fun j hj => ?_
  rw [hzero j (mem_range.mp hj), smul_zero]

/-- The off-diagonal estimate with the exact discarded binomial mass. -/
theorem norm_inner_pow_le_mass (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (u v : H) (n d : ℕ) (hzero : ∀ j ≤ d, ⟪u, (A^j) v⟫_ℂ = 0) :
    ‖⟪u, (A^n) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ * ‖A‖^n * discardedMass n d := by
  by_cases hn : n = 0
  · subst n
    rw [hzero 0 (Nat.zero_le _), norm_zero]
    exact mul_nonneg (by positivity) (discardedMass_nonneg _ _)
  by_cases ha : A = 0
  · simp [ha, zero_pow hn]
  have hr : 0 < ‖A‖ := norm_pos_iff.mpr ha
  let p := rescaledApproximation n d ‖A‖
  have hp := inner_polynomial_eq_zero A u v
    (d := d+1) (fun j hj => hzero j (Nat.le_of_lt_succ hj)) p
    (Nat.lt_succ_of_le (rescaled_degree_le n d _))
  have he : ⟪u, ((aeval A p - A^n) v)⟫_ℂ = -⟪u, (A^n) v⟫_ℂ := by
    simp only [sub_apply, inner_sub_right, hp, zero_sub]
  have hnorm : ‖aeval A p - A^n‖ ≤ ‖A‖^n * discardedMass n d :=
    norm_rescaledApproximation_error A hA hr (le_refl _) n d
  calc
    _ = ‖⟪u, ((aeval A p - A^n) v)⟫_ℂ‖ := by rw [he, norm_neg]
    _ ≤ ‖u‖ * ‖(aeval A p - A^n) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖aeval A p - A^n‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((aeval A p - A^n).le_opNorm v) (norm_nonneg _)
    _ ≤ ‖u‖ * ((‖A‖^n * discardedMass n d) * ‖v‖) := by gcongr
    _ = _ := by ring

/-- The Gaussian off-diagonal bound for a bounded self-adjoint operator.
The locality distance is encoded by exact vanishing of every lower-power
matrix coefficient. -/
theorem norm_inner_pow_le_gaussian (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (u v : H) (n d : ℕ) (hn : 0 < n)
    (hzero : ∀ j < d, ⟪u, (A^j) v⟫_ℂ = 0) :
    ‖⟪u, (A^n) v⟫_ℂ‖ ≤
      2 * ‖u‖ * ‖v‖ * ‖A‖^n * Real.exp (-(d:ℝ)^2/(2*n)) := by
  cases d with
  | zero =>
    simp only [Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero,
      zero_div, Real.exp_zero, mul_one]
    calc
      _ ≤ ‖u‖ * ‖(A^n) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A^n‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((A^n).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖u‖ * (‖A‖^n * ‖v‖) := by gcongr; exact norm_pow_le' A hn
      _ ≤ _ := by
        calc
          _ = ‖u‖ * ‖v‖ * ‖A‖^n := by ring
          _ ≤ 2 * (‖u‖ * ‖v‖ * ‖A‖^n) :=
            le_mul_of_one_le_left (by positivity) (by norm_num)
          _ = _ := by ring
  | succ d =>
    have h := norm_inner_pow_le_mass A hA u v n d
      (fun j hj => hzero j (Nat.lt_succ_of_le hj))
    have hm := discardedMass_le n d hn
    calc
      _ ≤ ‖u‖ * ‖v‖ * ‖A‖^n * discardedMass n d := h
      _ ≤ ‖u‖ * ‖v‖ * ‖A‖^n * (2 * Real.exp (-((d:ℝ)+1)^2/(2*n))) := by
        gcongr
      _ = _ := by push_cast; ring

end TruthMines.Core.Probability.CarneVaropoulos
