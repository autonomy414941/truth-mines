module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Jensen's local zero count for Dirichlet character functions

The outer radius is strictly less than two so the boundary lies in the half-plane of elementary
polynomial growth. The inner radius contains a full ordinate window of radius one on the right
half of the critical strip. Multiplicity is Mathlib's analytic divisor, not a count of distinct
zeros. Trivial characters are included by using their entire pole-removed function.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set MeromorphicOn

/-- The center of the local Jensen disc on the absolutely convergent line. -/
noncomputable def dirichletZeroCenter (t : ℝ) : ℂ := 2 + t * I

@[simp] theorem dirichletZeroCenter_re (t : ℝ) : (dirichletZeroCenter t).re = 2 := by
  simp [dirichletZeroCenter]

@[simp] theorem dirichletZeroCenter_im (t : ℝ) : (dirichletZeroCenter t).im = t := by
  simp [dirichletZeroCenter]

/-- Elementary growth on the outer circle, valid also on its entire closed disc. -/
theorem dirichlet_jensen_disc_growth {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) {w : ℂ} (hd : ‖w - dirichletZeroCenter t‖ ≤ 15 / 8) :
    ‖poleFreeLFunction χ w‖ ≤ 24 * N * (|t|+5)^2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (w - dirichletZeroCenter t)).trans hd)).1
  rw [Complex.sub_re, dirichletZeroCenter_re] at hr
  have hσ : 1 / 8 ≤ w.re := by linarith
  have hc : ‖dirichletZeroCenter t‖ ≤ 2 + |t| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (dirichletZeroCenter t)
  have hw1 : ‖w‖ + 1 ≤ |t| + 5 := by linarith [norm_le_norm_add_norm_sub' w (dirichletZeroCenter t)]
  calc ‖poleFreeLFunction χ w‖ ≤ 24 * N * (‖w‖ + 1) ^ 2 := by
          apply norm_poleFreeLFunction_le_of_re χ (by linarith) (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ 24 * (N : ℝ))]
    _ ≤ _ := by gcongr

/-- Explicit Jensen bound at every height and every modulus, retaining multiplicities. -/
theorem dirichlet_jensen_local_mass {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) :
    ((∑ᶠ z, divisor (poleFreeLFunction χ) (closedBall (dirichletZeroCenter t) (29 / 16)) z : ℤ) : ℝ)
      ≤ Real.log (48 * N * (|t| + 5) ^ 2) / Real.log (30 / 29) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hT : 5 ≤ |t| + 5 := by linarith [abs_nonneg t]
  have hM : 1 ≤ 24 * (N : ℝ) * (|t| + 5) ^ 2 := by
    calc (1 : ℝ) ≤ 24 * 1 * 5 ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have ha : AnalyticOnNhd ℂ (poleFreeLFunction χ) (closedBall (dirichletZeroCenter t) |15 / 8|) :=
    fun z _ => (differentiable_poleFreeLFunction χ).analyticAt z
  have hlo := half_le_norm_poleFreeLFunction χ (dirichletZeroCenter_re t)
  have hne : poleFreeLFunction χ (dirichletZeroCenter t) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hlo
    linarith
  have hj := ha.sum_divisor_le (r := (29 / 16 : ℝ)) (R := (15 / 8 : ℝ))
    (by norm_num) (by norm_num) hM hne (fun w hw => by
      have hd : ‖w - dirichletZeroCenter t‖ ≤ 15 / 8 := by
        simpa only [mem_closedBall_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] using
          (sphere_subset_closedBall hw)
      exact dirichlet_jensen_disc_growth χ t hd)
  have hratio : 24 * (N : ℝ) * (|t| + 5) ^ 2 / ‖poleFreeLFunction χ (dirichletZeroCenter t)‖
      ≤ 48 * N * (|t| + 5) ^ 2 := by
    apply (div_le_iff₀ (norm_pos_iff.mpr hne)).2
    nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 48 * (N : ℝ) * (|t| + 5) ^ 2)]
  rw [show |(29 / 16 : ℝ)| = 29 / 16 by norm_num,
    show (15 / 8 : ℝ) / (29 / 16) = 30 / 29 by norm_num] at hj
  exact hj.trans (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hne)) hratio)
    (Real.log_nonneg (by norm_num)))

/-- Geometric inclusion used before applying the functional equation to the left half-strip. -/
theorem mem_dirichlet_jensen_disk {t : ℝ} {z : ℂ} (hσ : 1 / 2 ≤ z.re) (hσ' : z.re ≤ 1)
    (ht : |z.im - t| ≤ 1) : z ∈ closedBall (dirichletZeroCenter t) (29 / 16) := by
  rw [mem_closedBall_iff_norm]
  have hn := Complex.normSq_eq_norm_sq (z - dirichletZeroCenter t)
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, dirichletZeroCenter_re,
    dirichletZeroCenter_im] at hn
  nlinarith [sq_nonneg (‖z - dirichletZeroCenter t‖ - 29 / 16),
    mul_nonneg (show 0 ≤ z.re - 1 / 2 by linarith) (show 0 ≤ 7 / 2 - z.re by linarith),
    mul_nonneg (show 0 ≤ 1 - (z.im - t) by linarith [(abs_le.mp ht).2])
      (show 0 ≤ 1 + (z.im - t) by linarith [(abs_le.mp ht).1])]

end TruthMines.Core.NumberTheory.Analytic
