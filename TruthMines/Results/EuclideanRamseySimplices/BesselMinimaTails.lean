module

public import TruthMines.Core.Geometry.SphericalRotationalAverage

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Recurrence Asymptotic Tail Bounds for `sphericalOmega d` (`d ∈ {8, 24}`)

Proves lightweight, integration-free asymptotic tail bounds on `sphericalOmega d x` by iterating
the three-term recurrence `x² * Ω_{d + 2}(x) = d * (d - 2) * (Ω_d(x) - Ω_{d - 2}(x))`
(`sq_mul_sphericalOmega_add_two`) from `|Ω_2(x)| ≤ 1` and `|Ω_4(x)| ≤ 2 / x`:

* `d = 8`, `x ≥ 14`: `-29485 / 1000000 ≤ sphericalOmega 8 x`
* `d = 24`, `x ≥ 60`: `-4755 / 10000000 ≤ sphericalOmega 24 x`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Global first-derivative bound `|Ω_d'(x)| ≤ 1` for all `d, x`. -/
theorem abs_sphericalOmegaDeriv_le_one (d : ℕ) (x : ℝ) :
    |sphericalOmegaDeriv d x| ≤ 1 := by
  unfold sphericalOmegaDeriv
  have hW := wallisIntegral_pos (d - 2)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hW)]
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hf : IntervalIntegrable
      (fun θ : ℝ => (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2))
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ : ℝ => (Real.sin θ) ^ (d - 2))
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (f := fun θ => (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2))
    (μ := MeasureTheory.volume) hpi
  have h2 :
      (∫ θ in (0 : ℝ)..Real.pi,
        |(-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2)|) ≤
      wallisIntegral (d - 2) := by
    unfold wallisIntegral
    refine intervalIntegral.integral_mono_on hpi hf.abs hg fun θ hθ => ?_
    have hsn : 0 ≤ (Real.sin θ) ^ (d - 2) :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (d - 2)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hsn]
    have hsc : |Real.sin (x * Real.cos θ)| * |Real.cos θ| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    exact mul_le_of_le_one_left hsn hsc
  calc (1 / wallisIntegral (d - 2)) *
        |∫ θ in (0 : ℝ)..Real.pi,
          (-Real.sin (x * Real.cos θ) * Real.cos θ) * (Real.sin θ) ^ (d - 2)|
    _ ≤ (1 / wallisIntegral (d - 2)) * wallisIntegral (d - 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (one_div_nonneg.mpr hW.le)
    _ = 1 := one_div_mul_cancel hW.ne'

/-- Global `O(1 / x)` decay of `Ω_4`: `|Ω_4(x)| ≤ 2 / x` for `x > 0`. -/
theorem abs_sphericalOmega_four_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 4 x| ≤ 2 / x := by
  have hshift := mul_sphericalOmega_add_two (d := 2) (by norm_num) x
  have habs : |x * sphericalOmega 4 x| ≤ 2 := by
    rw [hshift, abs_mul]
    have h2 : |(-(2 : Nat) : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith [abs_sphericalOmegaDeriv_le_one 2 x]
  rw [abs_mul, abs_of_pos hx] at habs
  exact (le_div_iff₀' hx).mpr habs

/-- Single-step algebraic recurrence upper bound (`d ≥ 4`, `0 < T ≤ x`):
if `|Ω_{d - 2}(x)| ≤ A` and `|Ω_d(x)| ≤ B`, then `|Ω_{d + 2}(x)| ≤ C` whenever
`d * (d - 2) * (B + A) / T² ≤ C`. -/
private theorem abs_sphericalOmega_step_le {d : ℕ} (hd : 4 ≤ d) {T x A B C : ℝ}
    (hT : 0 < T) (hx : T ≤ x)
    (hA : |sphericalOmega (d - 2) x| ≤ A) (hB : |sphericalOmega d x| ≤ B)
    (hC : (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (B + A) / T ^ 2 ≤ C) :
    |sphericalOmega (d + 2) x| ≤ C := by
  have hx_pos : 0 < x := lt_of_lt_of_le hT hx
  have hsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hrec := sq_mul_sphericalOmega_add_two hd x
  have hdiff : |sphericalOmega d x - sphericalOmega (d - 2) x| ≤ B + A := by
    calc |sphericalOmega d x - sphericalOmega (d - 2) x|
      _ ≤ |sphericalOmega d x| + |sphericalOmega (d - 2) x| := abs_sub _ _
      _ ≤ B + A := add_le_add hB hA
  have hAB_nn : 0 ≤ B + A := (abs_nonneg _).trans hdiff
  have hprod : x ^ 2 * |sphericalOmega (d + 2) x| ≤
      (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (B + A) := by
    calc x ^ 2 * |sphericalOmega (d + 2) x|
      _ = |x ^ 2 * sphericalOmega (d + 2) x| := by
          rw [abs_mul, abs_of_pos hsq_pos]
      _ = |(d : ℝ) * ((d - 2 : ℕ) : ℝ) * (sphericalOmega d x - sphericalOmega (d - 2) x)| := by
          rw [hrec]
      _ = (d : ℝ) * ((d - 2 : ℕ) : ℝ) * |sphericalOmega d x - sphericalOmega (d - 2) x| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (B + A) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hdiv : |sphericalOmega (d + 2) x| ≤ (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (B + A) / x ^ 2 :=
    (le_div_iff₀' hsq_pos).mpr hprod
  have hT2 : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hT.le hx 2
  calc |sphericalOmega (d + 2) x|
    _ ≤ (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (B + A) / x ^ 2 := hdiv
    _ ≤ (d : ℝ) * ((d - 2 : ℕ) : ℝ) * (B + A) / T ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hT) hT2
    _ ≤ C := hC

/-- 8D tail bound (`x ≥ 14`): `-29485 / 1000000 ≤ sphericalOmega 8 x`. -/
theorem sphericalOmega_eight_tail {x : ℝ} (hx : 14 ≤ x) :
    -(29485 : ℝ) / 1000000 ≤ sphericalOmega 8 x := by
  have hT : (0 : ℝ) < 14 := by norm_num
  have hx_pos : 0 < x := lt_of_lt_of_le hT hx
  have h2 : |sphericalOmega 2 x| ≤ 1 := abs_sphericalOmega_le_one 2 x
  have h4 : |sphericalOmega 4 x| ≤ 1 / 7 := by
    refine (abs_sphericalOmega_four_le hx_pos).trans ?_
    rw [div_le_iff₀ hx_pos]; linarith
  have h6 : |sphericalOmega 6 x| ≤ 16 / 343 :=
    abs_sphericalOmega_step_le (d := 4) (by norm_num) hT hx h2 h4 (by norm_num)
  have h8 : |sphericalOmega 8 x| ≤ 29485 / 1000000 :=
    abs_sphericalOmega_step_le (d := 6) (by norm_num) hT hx h4 h6 (by norm_num)
  linarith [(abs_le.mp h8).1]

/-- 24D tail bound (`x ≥ 60`): `-4755 / 10000000 ≤ sphericalOmega 24 x`. -/
theorem sphericalOmega_twentyFour_tail {x : ℝ} (hx : 60 ≤ x) :
    -(4755 : ℝ) / 10000000 ≤ sphericalOmega 24 x := by
  have hT : (0 : ℝ) < 60 := by norm_num
  have hx_pos : 0 < x := lt_of_lt_of_le hT hx
  have h2 : |sphericalOmega 2 x| ≤ 1 := abs_sphericalOmega_le_one 2 x
  have h4 : |sphericalOmega 4 x| ≤ 1 / 30 := by
    refine (abs_sphericalOmega_four_le hx_pos).trans ?_
    rw [div_le_iff₀ hx_pos]; linarith
  have h6 : |sphericalOmega 6 x| ≤ 1 / 400 :=
    abs_sphericalOmega_step_le (d := 4) (by norm_num) hT hx h2 h4 (by norm_num)
  have h8 : |sphericalOmega 8 x| ≤ 1 / 4000 :=
    abs_sphericalOmega_step_le (d := 6) (by norm_num) hT hx h4 h6 (by norm_num)
  have h10 : |sphericalOmega 10 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 8) (by norm_num) hT hx h6 h8 (by norm_num)
  have h12 : |sphericalOmega 12 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 10) (by norm_num) hT hx h8 h10 (by norm_num)
  have h14 : |sphericalOmega 14 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 12) (by norm_num) hT hx h10 h12 (by norm_num)
  have h16 : |sphericalOmega 16 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 14) (by norm_num) hT hx h12 h14 (by norm_num)
  have h18 : |sphericalOmega 18 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 16) (by norm_num) hT hx h14 h16 (by norm_num)
  have h20 : |sphericalOmega 20 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 18) (by norm_num) hT hx h16 h18 (by norm_num)
  have h22 : |sphericalOmega 22 x| ≤ 1 / 20000 :=
    abs_sphericalOmega_step_le (d := 20) (by norm_num) hT hx h18 h20 (by norm_num)
  have h24 : |sphericalOmega 24 x| ≤ 4755 / 10000000 :=
    abs_sphericalOmega_step_le (d := 22) (by norm_num) hT hx h20 h22 (by norm_num)
  linarith [(abs_le.mp h24).1]

end

end TruthMines.Results.EuclideanRamseySimplices

end
