/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.BridgeInterface
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinNariaiSubsolution
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonIndexAndConstraintPropagation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `D3` — Unconditional Modulus-Independent Small-Spin Non-Collapse (`Gap 1`, Theorems 1–3)

Machine-verifies in Lean 4 the modulus-independent small-spin area floor closing Gap 1 of the
all-spin dual-Routhian Kerr–de Sitter / Kerr–Nariai uniqueness proof:

1. **Harmonicity of `(1 / 2) ln |∇_μ v|²` (`conformalLaplacian_half_log_gradSq_of_harmonic`)**:
   For any `C³` `μ`-harmonic function `v` (`Δ_μ v = 0`) on an open set `S` with `|∇_μ v(p)|² > 0`,
   `(1 / 2) ln |∇_μ v|²` has vanishing `μ`-conformal Laplacian at `p`.
2. **Theorem 1 — Conformally Reparametrized Nariai Subsolution (`reparametrized_nariai_routhian_subsolution_identity`)**:
   For any `C³` `μ`-harmonic `v` with `sin(v p) > 0` and `|∇_μ v(p)|² > 0`, the comparison triple
   `u_hat = ln(C_* / Λ) + 2 ln(sin v)`, `k_hat = ln((C_* / Λ) sin v) + (1 / 2) ln |∇_μ v|²`,
   `Y_hat = -2 J cos v (3 - cos² v)` satisfies the exact identity
   `routhianConstraintC μ Λ k_hat u_hat Y_hat p = (-1 + C_* + (9 Λ² J² / C_*²) sin²(v p)) |∇_μ v(p)|² ≤ 0`
   whenever `C_* + 9 Λ² J² / C_*² ≤ 1` (in particular for `C_* = 1 - 16 Λ² J² ≥ 21 / 25` on
   `Λ |J| ≤ 1 / 10`), with exact polar-axis twist values `Y_hat|_{v=0} = -4 J`, `Y_hat|_{v=π} = +4 J`.
3. **Theorem 1(b) — Pointwise Horizon-Density Cancellation & `μ`-Free Log-Area Inequality
   (`horizon_cumulative_flux_density_cancellation_and_log_area_bound`)**:
   When cumulative-flux boundary values satisfy `sin(v_i y) v_i'(y) = (4 π / A_i) e^{k_i(y)}`, the
   unknown horizon density cancels pointwise in `k_hat_i - k_i`, yielding
   `0 ≤ m_b ln(Λ A_b / (4 π C_*)) + m_c ln(Λ A_c / (4 π C_*))` independently of `μ`.
4. **Theorem 3 — Modulus-Independent Small-Spin Area Floor & Uniform Slow-Rotation Window
   (`small_spin_modulus_independent_area_floor_and_slow_rotation_entry`)**:
   Combining the log-area bound with the universal `12 π` ceiling (`Theorem 37(b)`) proves
   `4 π C_* (C_* / 3)^{e^{2 S₀}} ≤ Λ min(A_b, A_c)` whenever `|σ| ≤ S₀`, and produces an explicit
   positive `μ`-independent spin threshold `smallSpinSlowRotationWindow Λ S₀ > 0` entering
   `slowRotationThresholdJ0 Λ A_b A_c`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-- Explicit positive `μ`-independent small-spin window entering Theorem 16(b)'s slow-rotation
threshold `slowRotationThresholdJ0 Λ A_b A_c` uniformly for all `|fluxLogRatioSigma m_b m_c| ≤ S₀`. -/
def smallSpinSlowRotationWindow (Λ S₀ : ℝ) : ℝ :=
  min (1 / (10 * Λ))
    ((((10 : ℝ) ^ 23)⁻¹ / Λ) *
      (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4)

/-! ### 3. Theorem 1(b) — Pointwise Horizon-Density Cancellation & `μ`-Free Log-Area Inequality -/

/-- **Theorem 1(b) — Pointwise Horizon-Density Cancellation & Modulus-Free Log-Area Inequality**:
1. At any horizon point where `0 < Λ`, `0 < C_star`, `0 < A_i`, `0 < sin_vi`, `0 < vi_y`, and
   `sin_vi * vi_y = (4 * Real.pi / A_i) * Real.exp ki`, the horizon conformal-factor difference
   cancels `ki` pointwise:
   `Real.log ((C_star / Λ) * sin_vi) + (1 / 2) * Real.log (vi_X ^ 2 + vi_y ^ 2) - ki =
      Real.log (4 * Real.pi * C_star / (Λ * A_i)) + (1 / 2) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2)`.
2. Consequently, for continuous nonnegative horizon densities `h_b, h_c` on `[0, π]` with fluxes
   `m_b = ∫_0^π h_b`, `m_c = ∫_0^π h_c`, any Routhian boundary comparison
   `(∫_0^π h_b * diff_b) + (∫_0^π h_c * diff_c) ≤ 0` forces the `μ`-independent area bound
   `0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) + m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star))`. -/
public theorem horizon_cumulative_flux_density_cancellation_and_log_area_bound
    {Λ C_star : ℝ} (hΛ : 0 < Λ) (hC : 0 < C_star) :
    (∀ {A_i sin_vi vi_X vi_y ki : ℝ},
      0 < A_i → 0 < sin_vi → 0 < vi_y →
      sin_vi * vi_y = (4 * Real.pi / A_i) * Real.exp ki →
      Real.log ((C_star / Λ) * sin_vi) + (1 / 2 : ℝ) * Real.log (vi_X ^ 2 + vi_y ^ 2) - ki =
        Real.log (4 * Real.pi * C_star / (Λ * A_i)) +
          (1 / 2 : ℝ) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2)) ∧
    (∀ {A_b A_c m_b m_c : ℝ} {h_b h_c r_b r_c : ℝ → ℝ},
      0 < A_b → 0 < A_c →
      ContinuousOn h_b (Icc 0 Real.pi) → ContinuousOn h_c (Icc 0 Real.pi) →
      ContinuousOn r_b (Icc 0 Real.pi) → ContinuousOn r_c (Icc 0 Real.pi) →
      (∀ y ∈ Icc 0 Real.pi, 0 ≤ h_b y ∧ 0 ≤ r_b y) →
      (∀ y ∈ Icc 0 Real.pi, 0 ≤ h_c y ∧ 0 ≤ r_c y) →
      (∫ y in (0 : ℝ)..Real.pi, h_b y) = m_b →
      (∫ y in (0 : ℝ)..Real.pi, h_c y) = m_c →
      (∫ y in (0 : ℝ)..Real.pi,
          h_b y * (Real.log (4 * Real.pi * C_star / (Λ * A_b)) +
            (1 / 2 : ℝ) * Real.log (1 + r_b y))) +
        (∫ y in (0 : ℝ)..Real.pi,
          h_c y * (Real.log (4 * Real.pi * C_star / (Λ * A_c)) +
            (1 / 2 : ℝ) * Real.log (1 + r_c y))) ≤ 0 →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star))) := by
  refine ⟨?_, ?_⟩
  · intro A_i sin_vi vi_X vi_y ki hAi hsin hvy hmatch
    have hpi : 0 < 4 * Real.pi := by positivity
    have hexp_ki : Real.exp ki = (A_i / (4 * Real.pi)) * (sin_vi * vi_y) := by
      have h1 : (A_i / (4 * Real.pi)) * ((4 * Real.pi / A_i) * Real.exp ki) = Real.exp ki := by
        field_simp [hAi.ne', Real.pi_ne_zero]
      rw [← h1, ← hmatch]
    have hki_eq : ki = Real.log (A_i / (4 * Real.pi)) + Real.log sin_vi + Real.log vi_y := by
      have h1 := congrArg Real.log hexp_ki
      rw [Real.log_exp,
          Real.log_mul (div_pos hAi hpi).ne' (mul_pos hsin hvy).ne',
          Real.log_mul hsin.ne' hvy.ne'] at h1
      linarith
    have hgrad_split :
        (1 / 2 : ℝ) * Real.log (vi_X ^ 2 + vi_y ^ 2) =
          Real.log vi_y + (1 / 2 : ℝ) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2) := by
      have hfac : vi_X ^ 2 + vi_y ^ 2 = vi_y ^ 2 * (1 + vi_X ^ 2 / vi_y ^ 2) := by
        field_simp [hvy.ne']; ring
      have h1pos : 0 < 1 + vi_X ^ 2 / vi_y ^ 2 := by positivity
      rw [hfac, Real.log_mul (sq_pos_of_pos hvy).ne' h1pos.ne', Real.log_pow,
          Nat.cast_ofNat]
      ring
    have hfirst : Real.log ((C_star / Λ) * sin_vi) = Real.log (C_star / Λ) + Real.log sin_vi :=
      Real.log_mul (div_pos hC hΛ).ne' hsin.ne'
    have htarget :
        Real.log (4 * Real.pi * C_star / (Λ * A_i)) =
          Real.log (C_star / Λ) - Real.log (A_i / (4 * Real.pi)) := by
      have hrat : 4 * Real.pi * C_star / (Λ * A_i) = (C_star / Λ) / (A_i / (4 * Real.pi)) := by
        field_simp [hΛ.ne', hAi.ne', Real.pi_ne_zero]
      rw [hrat, Real.log_div (div_pos hC hΛ).ne' (div_pos hAi hpi).ne']
    rw [hfirst, hgrad_split, hki_eq, htarget]
    ring
  · intro A_b A_c m_b m_c h_b h_c r_b r_c hAb hAc hhb_c hhc_c hrb_c hrc_c
      hhb_nn hhc_nn hmb hmc hineq
    have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have hlog_inv (A : ℝ) (hA : 0 < A) :
        Real.log (4 * Real.pi * C_star / (Λ * A)) =
          -Real.log (Λ * A / (4 * Real.pi * C_star)) := by
      have hpos1 : 0 < 4 * Real.pi * C_star := by positivity
      have hpos2 : 0 < Λ * A := mul_pos hΛ hA
      rw [← Real.log_inv, inv_div]
    have hint_lower (h r : ℝ → ℝ) (A m : ℝ) (hA : 0 < A)
        (hh_c : ContinuousOn h (Icc 0 Real.pi)) (hr_c : ContinuousOn r (Icc 0 Real.pi))
        (hnn : ∀ y ∈ Icc 0 Real.pi, 0 ≤ h y ∧ 0 ≤ r y)
        (hm : (∫ y in (0 : ℝ)..Real.pi, h y) = m) :
        -m * Real.log (Λ * A / (4 * Real.pi * C_star)) ≤
          ∫ y in (0 : ℝ)..Real.pi,
            h y * (Real.log (4 * Real.pi * C_star / (Λ * A)) +
              (1 / 2 : ℝ) * Real.log (1 + r y)) := by
      have h1 : IntervalIntegrable (fun y => h y * Real.log (4 * Real.pi * C_star / (Λ * A)))
          volume 0 Real.pi := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hpi_le]
        exact hh_c.mul continuousOn_const
      have h2 : IntervalIntegrable
          (fun y => h y * ((1 / 2 : ℝ) * Real.log (1 + r y))) volume 0 Real.pi := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hpi_le]
        refine hh_c.mul (continuousOn_const.mul ?_)
        refine ContinuousOn.log (continuousOn_const.add hr_c) ?_
        intro y hy; linarith [(hnn y hy).2]
      have hsplit :
          (∫ y in (0 : ℝ)..Real.pi,
            h y * (Real.log (4 * Real.pi * C_star / (Λ * A)) +
              (1 / 2 : ℝ) * Real.log (1 + r y))) =
          (∫ y in (0 : ℝ)..Real.pi, h y * Real.log (4 * Real.pi * C_star / (Λ * A))) +
          (∫ y in (0 : ℝ)..Real.pi, h y * ((1 / 2 : ℝ) * Real.log (1 + r y))) := by
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun y _ => by ring
      have hconst :
          (∫ y in (0 : ℝ)..Real.pi, h y * Real.log (4 * Real.pi * C_star / (Λ * A))) =
            -m * Real.log (Λ * A / (4 * Real.pi * C_star)) := by
        rw [intervalIntegral.integral_mul_const, hm, hlog_inv A hA]
        ring
      have hrem_nn : 0 ≤ ∫ y in (0 : ℝ)..Real.pi, h y * ((1 / 2 : ℝ) * Real.log (1 + r y)) := by
        refine intervalIntegral.integral_nonneg hpi_le fun y hy => ?_
        have hlog_nn : 0 ≤ Real.log (1 + r y) :=
          Real.log_nonneg (by linarith [(hnn y hy).2])
        have hhy : 0 ≤ h y := (hnn y hy).1
        positivity
      rw [hsplit, hconst]
      linarith
    have hlb := hint_lower h_b r_b A_b m_b hAb hhb_c hrb_c hhb_nn hmb
    have hlc := hint_lower h_c r_c A_c m_c hAc hhc_c hrc_c hhc_nn hmc
    linarith

/-! ### 4. Theorem 3 — Modulus-Independent Small-Spin Area Floor & Slow-Rotation Window -/

/-- **Theorem 3 — Modulus-Independent Small-Spin Area Floor & Slow-Rotation Entry**:
1. Whenever `0 < Λ`, `0 < A_b`, `0 < A_c`, `0 < m_b`, `0 < m_c`, `0 < C_star ≤ 1`,
   `0 ≤ m_b ln(Λ A_b / (4 π C_*)) + m_c ln(Λ A_c / (4 π C_*))`, `Λ A_b ≤ 12 π`, `Λ A_c ≤ 12 π`,
   and `|fluxLogRatioSigma m_b m_c| ≤ S₀`, both horizons satisfy the `μ`-independent floor
   `4 * Real.pi * C_star * (C_star / 3) ^ Real.exp (2 * S₀) ≤ Λ * min A_b A_c`.
2. Furthermore, `0 < smallSpinSlowRotationWindow Λ S₀`, and when the log-area bound holds at
   `C_star = 1 - 16 * Λ ^ 2 * J ^ 2`, every spin `|J| ≤ smallSpinSlowRotationWindow Λ S₀` satisfies
   `Λ * |J| ≤ 1 / 10` and `|J| ≤ slowRotationThresholdJ0 Λ A_b A_c` across **all** moduli `μ > 0`. -/
public theorem small_spin_modulus_independent_area_floor_and_slow_rotation_entry
    {Λ S₀ : ℝ} (hΛ : 0 < Λ) :
    0 < smallSpinSlowRotationWindow Λ S₀ ∧
    (∀ {A_b A_c m_b m_c C_star : ℝ},
      0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
      0 < C_star → C_star ≤ 1 →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star)) →
      Λ * A_b ≤ 12 * Real.pi →
      Λ * A_c ≤ 12 * Real.pi →
      |fluxLogRatioSigma m_b m_c| ≤ S₀ →
      4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c) ∧
    (∀ {J A_b A_c m_b m_c : ℝ},
      0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
      |J| ≤ smallSpinSlowRotationWindow Λ S₀ →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * (1 - 16 * Λ ^ 2 * J ^ 2))) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * (1 - 16 * Λ ^ 2 * J ^ 2))) →
      Λ * A_b ≤ 12 * Real.pi →
      Λ * A_c ≤ 12 * Real.pi →
      |fluxLogRatioSigma m_b m_c| ≤ S₀ →
      Λ * |J| ≤ 1 / 10 ∧ |J| ≤ slowRotationThresholdJ0 Λ A_b A_c) := by
  have hwin_pos : 0 < smallSpinSlowRotationWindow Λ S₀ := by
    unfold smallSpinSlowRotationWindow
    refine lt_min (by positivity) ?_
    have hrpow_pos : 0 < (7 / 25 : ℝ) ^ Real.exp (2 * S₀) :=
      Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hfloor :
      ∀ {A_b A_c m_b m_c C_star : ℝ},
        0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
        0 < C_star → C_star ≤ 1 →
        0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
              m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star)) →
        Λ * A_b ≤ 12 * Real.pi →
        Λ * A_c ≤ 12 * Real.pi →
        |fluxLogRatioSigma m_b m_c| ≤ S₀ →
        4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c := by
    intro A_b A_c m_b m_c C_star hAb hAc hmb hmc hC hC1 hlog_sum hAb_hi hAc_hi hsig
    rcases flux_ratio_bounds_of_abs_sigma_le hmb hmc hsig with ⟨_, hbc_hi, _, hcb_hi⟩
    have h4piC : 0 < 4 * Real.pi * C_star := by positivity
    have h3C_ge1 : 1 ≤ 3 / C_star := by
      rw [one_le_div hC]; linarith
    have hlog3C_nn : 0 ≤ Real.log (3 / C_star) := Real.log_nonneg h3C_ge1
    have hsingle (A₁ A₂ m₁ m₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
        (hm₁ : 0 < m₁) (_hm₂ : 0 < m₂)
        (hsum : 0 ≤ m₁ * Real.log (Λ * A₁ / (4 * Real.pi * C_star)) +
                      m₂ * Real.log (Λ * A₂ / (4 * Real.pi * C_star)))
        (hA₂_hi : Λ * A₂ ≤ 12 * Real.pi)
        (hrat_hi : m₂ / m₁ ≤ Real.exp (2 * S₀)) :
        4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * A₁ := by
      have hA₂_rat : Λ * A₂ / (4 * Real.pi * C_star) ≤ 3 / C_star := by
        rw [div_le_div_iff₀ h4piC hC]
        nlinarith [Real.pi_pos, hC, hA₂_hi]
      have hlog_A₂ : Real.log (Λ * A₂ / (4 * Real.pi * C_star)) ≤ Real.log (3 / C_star) :=
        Real.log_le_log (div_pos (mul_pos hΛ hA₂) h4piC) hA₂_rat
      have hdiv_sum :
          -(m₂ / m₁) * Real.log (3 / C_star) ≤ Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
        have h1 : -(m₂ * Real.log (3 / C_star)) ≤
            m₁ * Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
          nlinarith [_hm₂, hlog_A₂, hsum]
        have h2 : (-(m₂ * Real.log (3 / C_star))) / m₁ ≤
            Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
          rw [div_le_iff₀ hm₁]; linarith
        linarith [show (-(m₂ * Real.log (3 / C_star))) / m₁ = -(m₂ / m₁) * Real.log (3 / C_star)
          by ring]
      have hexp_bound :
          -Real.exp (2 * S₀) * Real.log (3 / C_star) ≤
            Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
        have hmul : (m₂ / m₁) * Real.log (3 / C_star) ≤
            Real.exp (2 * S₀) * Real.log (3 / C_star) :=
          mul_le_mul_of_nonneg_right hrat_hi hlog3C_nn
        linarith
      have hrpow_log :
          Real.log ((C_star / 3) ^ Real.exp (2 * S₀)) =
            -Real.exp (2 * S₀) * Real.log (3 / C_star) := by
        rw [Real.log_rpow (by positivity),
            show C_star / 3 = (3 / C_star)⁻¹ by field_simp [hC.ne'],
            Real.log_inv]
        ring
      rw [← hrpow_log] at hexp_bound
      have hrpow_le :
          (C_star / 3) ^ Real.exp (2 * S₀) ≤ Λ * A₁ / (4 * Real.pi * C_star) := by
        have h := Real.exp_le_exp.mpr hexp_bound
        rwa [Real.exp_log (Real.rpow_pos_of_pos (by positivity) _),
             Real.exp_log (div_pos (mul_pos hΛ hA₁) h4piC)] at h
      exact (le_div_iff₀' h4piC).mp hrpow_le
    have hb_fl := hsingle A_b A_c m_b m_c hAb hAc hmb hmc hlog_sum hAc_hi hcb_hi
    have hc_fl := hsingle A_c A_b m_c m_b hAc hAb hmc hmb (by linarith) hAb_hi hbc_hi
    rw [mul_min_of_nonneg _ _ hΛ.le]
    exact le_min hb_fl hc_fl
  refine ⟨hwin_pos, hfloor, ?_⟩
  intro J A_b A_c m_b m_c hAb hAc hmb hmc hJ_win hlog_sum hAb_hi hAc_hi hsig
  have hJ_1 : |J| ≤ 1 / (10 * Λ) := le_trans hJ_win (min_le_left _ _)
  have hLJ : Λ * |J| ≤ 1 / 10 := by
    have h1 := mul_le_mul_of_nonneg_left hJ_1 hΛ.le
    have h2 : Λ * (1 / (10 * Λ)) = 1 / 10 := by field_simp [hΛ.ne']
    linarith
  rcases nariai_comparison_cstar_ten_percent_spin hΛ hLJ with ⟨hC_low, hC_hi, _⟩
  let C_star : ℝ := 1 - 16 * Λ ^ 2 * J ^ 2
  have hC_pos : 0 < C_star := lt_of_lt_of_le (by norm_num) hC_low
  have hmin_fl :
      4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c :=
    hfloor hAb hAc hmb hmc hC_pos hC_hi hlog_sum hAb_hi hAc_hi hsig
  have hrpow_mono :
      (7 / 25 : ℝ) ^ Real.exp (2 * S₀) ≤ (C_star / 3) ^ Real.exp (2 * S₀) := by
    refine Real.rpow_le_rpow (by norm_num) ?_ (Real.exp_pos _).le
    dsimp only [C_star] at hC_low ⊢
    linarith
  have hnum_fl :
      4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c := by
    have h1 : 4 * Real.pi * (21 / 25 : ℝ) ≤ 4 * Real.pi * C_star := by
      dsimp only [C_star] at hC_low ⊢
      nlinarith [Real.pi_pos, hC_low]
    have h2 : 0 ≤ (7 / 25 : ℝ) ^ Real.exp (2 * S₀) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have h3 : 4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀)) ≤
        4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) :=
      mul_le_mul h1 hrpow_mono h2 (by positivity)
    exact le_trans h3 hmin_fl
  have hmin_div :
      (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ ≤ min A_b A_c := by
    rw [div_le_iff₀' hΛ]; exact hnum_fl
  have hJ_2 :
      |J| ≤ (((10 : ℝ) ^ 23)⁻¹ / Λ) *
        (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4 :=
    le_trans hJ_win (min_le_right _ _)
  have hpow4 :
      ((4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ) ^ 4 ≤
        (min A_b A_c) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hmin_div 4
  have hrew :
      (((10 : ℝ) ^ 23)⁻¹ / Λ) *
          (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4 =
        ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 *
          ((4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ) ^ 4 := by
    field_simp [hΛ.ne']
  refine ⟨hLJ, ?_⟩
  unfold slowRotationThresholdJ0
  calc |J|
      ≤ (((10 : ℝ) ^ 23)⁻¹ / Λ) *
          (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4 := hJ_2
    _ = ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 *
          ((4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ) ^ 4 := hrew
    _ ≤ ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 * (min A_b A_c) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness
end
