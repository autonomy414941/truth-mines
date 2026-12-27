/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaRatio

/-! # Two-sided exponential Gamma bounds on vertical strips

The exact half-line identity and the uniform upper and lower bounds on each closed
positive-real-part strip follow from the existing Gamma ratio estimate.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex Filter Set
open scoped BigOperators Topology ComplexConjugate Real

noncomputable section

/-! ## 3. Exact Critical-Line Gamma Norm & Polynomial Vertical Strip Bounds -/

/-- Exact critical-line Gamma norm identity $\|\Gamma(1/2 + i t)\|^2 = \pi / \cosh(\pi t)$. -/
lemma norm_sq_gamma_half_add_mul_I_eq (t : ℝ) :
    ‖Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1sub : 1 - z = conj z := by
    dsimp [z]; apply Complex.ext <;> simp; norm_num
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1sub, Complex.Gamma_conj, Complex.mul_conj'] at href
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    dsimp [z]
    rw [show (Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ((Real.pi * t : ℝ) : ℂ) * I + (Real.pi : ℂ) / 2 by push_cast; ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      mul_zero, zero_add, mul_one, Complex.cos, Complex.ofReal_cosh, Complex.cosh]
    have hi1 : (((Real.pi * t : ℝ) : ℂ) * I) * I = -((Real.pi * t : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    have hi2 : (-(((Real.pi * t : ℝ) : ℂ) * I)) * I = ((Real.pi * t : ℝ) : ℂ) := by
      rw [neg_mul, hi1, neg_neg]
    rw [hi1, hi2, add_comm (Complex.exp (-((Real.pi * t : ℝ) : ℂ)))]
  rw [hsin, ← Complex.ofReal_div, ← Complex.ofReal_pow] at href
  exact Complex.ofReal_injective href

lemma norm_sq_gamma_half_add_mul_I (t : ℝ) :
    (Real.pi / 2) * Real.exp (-Real.pi * |t|) ≤
        ‖Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ∧
      ‖Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        (2 * Real.pi) * Real.exp (-Real.pi * |t|) := by
  rw [norm_sq_gamma_half_add_mul_I_eq t]
  have hcosh_pos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hcosh_ge : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_neg ht, show -(Real.pi * t) = Real.pi * (-t) by ring]
      linarith [Real.exp_pos (Real.pi * t)]
  have hcosh_le : Real.cosh (Real.pi * t) ≤ 2 * Real.exp (Real.pi * |t|) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (Real.pi * t) ≤ Real.exp (Real.pi * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self t) Real.pi_pos.le)
    have h2 : Real.exp (-(Real.pi * t)) ≤ Real.exp (Real.pi * |t|) := by
      rw [show -(Real.pi * t) = Real.pi * (-t) by ring]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs t) Real.pi_pos.le)
    linarith [Real.exp_pos (Real.pi * |t|)]
  have hexp_inv : (Real.exp (Real.pi * |t|))⁻¹ = Real.exp (-Real.pi * |t|) := by
    rw [← Real.exp_neg, neg_mul]
  constructor
  · calc (Real.pi / 2) * Real.exp (-Real.pi * |t|)
        = Real.pi / (2 * Real.exp (Real.pi * |t|)) := by rw [← hexp_inv]; ring
      _ ≤ Real.pi / Real.cosh (Real.pi * t) :=
          div_le_div_of_nonneg_left Real.pi_pos.le hcosh_pos hcosh_le
  · calc Real.pi / Real.cosh (Real.pi * t)
        ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = (2 * Real.pi) * Real.exp (-Real.pi * |t|) := by rw [← hexp_inv]; ring

/-- Uniform Gamma upper and lower vertical bounds on any positive real-part strip `[a, b]`. -/
lemma exists_gamma_strip_exp_bounds {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ (C₁ C₂ M : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 ≤ M ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        C₁ * ((1 + |s.im|) ^ (-M)) * Real.exp (-(Real.pi / 2) * |s.im|) ≤ ‖Gamma s‖ ∧
        ‖Gamma s‖ ≤ C₂ * ((1 + |s.im|) ^ M) * Real.exp (-(Real.pi / 2) * |s.im|) := by
  let a' : ℝ := min a (1 / 2)
  let b' : ℝ := max b (1 / 2)
  have ha'_pos : 0 < a' := lt_min ha (by norm_num)
  have ha'b' : a' ≤ b' := (min_le_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hrat⟩ := gamma_ratio_vertical_strip ha'_pos ha'b'
  let M : ℝ := max (|a' - 1 / 2|) (|b' - 1 / 2|) + 1
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  let K : ℝ := Real.exp (C * (b' - a'))
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨Real.sqrt (Real.pi / 2) / K, Real.sqrt (2 * Real.pi) * K, M,
    by positivity, by positivity, hM_nonneg, ?_⟩
  intro s hsa hsb
  have hs_eq : s = ((s.re : ℂ) + ((s.im : ℂ) * I)) := by apply Complex.ext <;> simp
  have hsa' : a' ≤ s.re := (min_le_left _ _).trans hsa
  have hsb' : s.re ≤ b' := hsb.trans (le_max_left _ _)
  have hhalf_a' : a' ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hhalf_b' : (1 / 2 : ℝ) ≤ b' := le_max_right _ _
  obtain ⟨hsq_lo, hsq_hi⟩ := norm_sq_gamma_half_add_mul_I s.im
  let z_half : ℂ := (1 / 2 : ℂ) + (s.im : ℂ) * I
  have hGhalf_ne : Gamma z_half ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by dsimp [z_half]; norm_num)
  have hGs_ne : Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le ha hsa)
  have hhalf_hi : ‖Gamma z_half‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |s.im|) := by
    have h1 := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      show Real.exp (-Real.pi * |s.im|) = (Real.exp (-(Real.pi / 2) * |s.im|)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le] at h1
    exact h1
  have hhalf_lo : Real.sqrt (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |s.im|) ≤ ‖Gamma z_half‖ := by
    have h1 := Real.sqrt_le_sqrt hsq_lo
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
      show Real.exp (-Real.pi * |s.im|) = (Real.exp (-(Real.pi / 2) * |s.im|)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le] at h1
    exact h1
  have h1y : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have habs_diff : |s.re - 1 / 2| ≤ b' - a' := by rw [abs_le]; constructor <;> linarith
  have habs_M : |s.re - 1 / 2| ≤ M := by
    dsimp [M]
    have h1 : s.re - 1 / 2 ≤ max (|a' - 1 / 2|) (|b' - 1 / 2|) :=
      ((sub_le_sub_right hsb' _).trans (le_abs_self _)).trans (le_max_right _ _)
    have h2 : -(s.re - 1 / 2) ≤ max (|a' - 1 / 2|) (|b' - 1 / 2|) := by
      have : 1 / 2 - s.re ≤ |a' - 1 / 2| := by
        rw [← abs_neg, neg_sub]; exact (sub_le_sub_left hsa' _).trans (le_abs_self _)
      exact (by linarith : -(s.re - 1 / 2) ≤ |a' - 1 / 2|).trans (le_max_left _ _)
    have hmax : |s.re - 1 / 2| ≤ max (|a' - 1 / 2|) (|b' - 1 / 2|) :=
      abs_le.mpr ⟨by linarith, h1⟩
    linarith
  constructor
  · have hr := hrat s.re (1 / 2) s.im 0 hsa' hsb' hhalf_a' hhalf_b'
    simp only [add_zero, abs_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hr
    rw [← hs_eq, norm_div] at hr
    have hexp_le : Real.exp (C * |1 / 2 - s.re|) ≤ K := by
      dsimp [K]; rw [abs_sub_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_diff hC.le)
    have hrpow_le : (1 + |s.im|) ^ ((1 / 2 : ℝ) - s.re) ≤ (1 + |s.im|) ^ M :=
      Real.rpow_le_rpow_of_exponent_le h1y ((le_abs_self _).trans (by rwa [abs_sub_comm]))
    have hprod_le : ‖Gamma z_half‖ ≤ (K * (1 + |s.im|) ^ M) * ‖Gamma s‖ := by
      have hdiv := (div_le_iff₀ (norm_pos_iff.mpr hGs_ne)).mp hr
      refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul hexp_le hrpow_le (by positivity) (by positivity)
    have hKM_pos : 0 < K * (1 + |s.im|) ^ M := by positivity
    have hlo' : ‖Gamma z_half‖ / (K * (1 + |s.im|) ^ M) ≤ ‖Gamma s‖ :=
      (div_le_iff₀ hKM_pos).mpr (by linarith)
    refine le_trans ?_ hlo'
    rw [Real.rpow_neg (by positivity)]
    calc (Real.sqrt (Real.pi / 2) / K) * ((1 + |s.im|) ^ M)⁻¹ * Real.exp (-(Real.pi / 2) * |s.im|)
        = (Real.sqrt (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |s.im|)) / (K * (1 + |s.im|) ^ M) := by
            field_simp [hK_pos.ne']
      _ ≤ ‖Gamma z_half‖ / (K * (1 + |s.im|) ^ M) :=
          div_le_div_of_nonneg_right hhalf_lo hKM_pos.le
  · have hr := hrat (1 / 2) s.re s.im 0 hhalf_a' hhalf_b' hsa' hsb'
    simp only [add_zero, abs_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hr
    rw [← hs_eq, norm_div] at hr
    have hexp_le : Real.exp (C * |s.re - 1 / 2|) ≤ K := by
      dsimp [K]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_diff hC.le)
    have hrpow_le : (1 + |s.im|) ^ (s.re - 1 / 2) ≤ (1 + |s.im|) ^ M :=
      Real.rpow_le_rpow_of_exponent_le h1y ((le_abs_self _).trans habs_M)
    have hdiv := (div_le_iff₀ (norm_pos_iff.mpr hGhalf_ne)).mp hr
    calc ‖Gamma s‖
        ≤ (Real.exp (C * |s.re - 1 / 2|) * (1 + |s.im|) ^ (s.re - 1 / 2)) * ‖Gamma z_half‖ := hdiv
      _ ≤ (K * (1 + |s.im|) ^ M) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |s.im|)) :=
          mul_le_mul (mul_le_mul hexp_le hrpow_le (by positivity) hK_pos.le) hhalf_hi
            (norm_nonneg _) (by positivity)
      _ = (Real.sqrt (2 * Real.pi) * K) * ((1 + |s.im|) ^ M) * Real.exp (-(Real.pi / 2) * |s.im|) := by
          ring

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
