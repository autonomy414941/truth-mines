import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Basic

/-!
# Smooth Cesàro Perron Formula and Holomorphic Rectangle Contour Shift

Establishes:
1. `cesaro_perron_single_term`: for every `y > 0` and `σ > 0`,
   `(2π)⁻¹ ∫_{-∞}^{∞} y^{σ + 1 + i t} / ((σ + i t)(σ + 1 + i t)) dt = max(0, y - 1)`,
   proved without residue calculus via `dslope` removable-singularity regularization and Cauchy's
   rectangle theorem.
2. `cesaro_perron_LSeries`: for any sequence `f : ℕ → ℂ`, `σ > 0` with
   `LSeriesSummable f (σ : ℂ)`, and `X ≥ 1`,
   `∑_{1 ≤ n ≤ ⌊X⌋₊} (X - n) f(n) = (2π)⁻¹ ∫_{-∞}^{∞} L f (σ + i t) * cesaroKernel X (σ + i t) dt`.
3. `holomorphic_cesaro_contour_bound`: shifting the truncated integral `[-T, T]` across a pole-free
   rectangle `[σ₁, σ₀] × [-T, T]` (`1 / 2 ≤ σ₁ ≤ σ₀ ≤ 2`, `1 < σ₀`, `T ≥ 2`) bounds the Cesàro sum by
   `B * X ^ (σ₁ + 1) + (S₀ + B) * X ^ (σ₀ + 1) / T`.
-/

set_option autoImplicit false

open scoped BigOperators LSeries.notation Interval
open Complex MeasureTheory Set Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Smooth Cesàro kernel and vertical integrability -/

/-- Smooth Cesàro Perron kernel `exp(log(y) * (s + 1)) / (s * (s + 1))`, equal to
`y ^ (s + 1) / (s * (s + 1))` for `y > 0`. -/
noncomputable def cesaroKernel (y : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log y : ℂ) * (s + 1)) / (s * (s + 1))

lemma cesaroKernel_eq_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) :
    cesaroKernel y s = (y : ℂ) ^ (s + 1) / (s * (s + 1)) := by
  dsimp [cesaroKernel]
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero hy_ne, Complex.ofReal_log hy.le]

lemma norm_exp_log_mul {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖Complex.exp ((Real.log y : ℂ) * (s + 1))‖ = y ^ (s.re + 1) := by
  rw [Complex.norm_exp]
  have hre : ((Real.log y : ℂ) * (s + 1)).re = Real.log y * (s.re + 1) := by
    simp [mul_re]
  rw [hre, Real.rpow_def_of_pos hy]

lemma sq_add_sq_le_norm_denom {c m : ℝ} (hm : 0 ≤ m) (hc : m ≤ |c|) (hc1 : m ≤ |c + 1|) (t : ℝ) :
    m ^ 2 + t ^ 2 ≤ ‖((c : ℂ) + (t : ℂ) * I) * (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  have h1 : m ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, add_im, zero_add, mul_im]
    have hmc : m ^ 2 ≤ c ^ 2 := by
      have := pow_le_pow_left₀ hm hc 2
      rwa [sq_abs] at this
    linarith
  have h2 : m ^ 2 + t ^ 2 ≤ ‖((c + 1 : ℝ) : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, add_im, zero_add, mul_im]
    have hmc1 : m ^ 2 ≤ (c + 1) ^ 2 := by
      have := pow_le_pow_left₀ hm hc1 2
      rwa [sq_abs] at this
    linarith
  have hsq : (m ^ 2 + t ^ 2) ^ 2 ≤
      ‖((c : ℂ) + (t : ℂ) * I) * (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    rw [norm_mul, mul_pow, sq (m ^ 2 + t ^ 2), sq ‖(c : ℂ) + (t : ℂ) * I‖,
      sq ‖((c + 1 : ℝ) : ℂ) + (t : ℂ) * I‖]
    have h1' : m ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖ := by
      simpa only [← sq] using h1
    have h2' : m ^ 2 + t ^ 2 ≤ ‖((c + 1 : ℝ) : ℂ) + (t : ℂ) * I‖ *
        ‖((c + 1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      simpa only [← sq] using h2
    exact mul_le_mul h1' h2' (by positivity) (by positivity)
  nlinarith [norm_nonneg (((c : ℂ) + (t : ℂ) * I) * (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)),
    show 0 ≤ m ^ 2 + t ^ 2 by positivity]

lemma integrable_inv_sq_add_sq {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ => 1 / (m ^ 2 + t ^ 2)) ∧
    (∫ t : ℝ, 1 / (m ^ 2 + t ^ 2)) = Real.pi / m := by
  have hrew : (fun t : ℝ => 1 / (m ^ 2 + t ^ 2)) =
      fun t : ℝ => (1 / m ^ 2) * (1 + ((1 / m) * t) ^ 2)⁻¹ := by
    ext t
    field_simp [hm.ne']
  rw [hrew]
  have hint := (integrable_inv_one_add_mul_sq (b := 1 / m) (one_div_ne_zero hm.ne')).const_mul
    (1 / m ^ 2)
  refine ⟨hint, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (one_div_pos.mpr hm)]
  field_simp [hm.ne']

lemma integrable_and_norm_cesaroKernel_vertical {y c m : ℝ} (hy : 0 < y)
    (hm : 0 < m) (hc : m ≤ |c|) (hc1 : m ≤ |c + 1|) :
    Integrable (fun t : ℝ => cesaroKernel y ((c : ℂ) + (t : ℂ) * I)) ∧
    (∫ t : ℝ, ‖cesaroKernel y ((c : ℂ) + (t : ℂ) * I)‖) ≤ y ^ (c + 1) * Real.pi / m := by
  have hcont : Continuous (fun t : ℝ => cesaroKernel y ((c : ℂ) + (t : ℂ) * I)) := by
    dsimp [cesaroKernel]
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro t
    have hden_pos : 0 < m ^ 2 + t ^ 2 := by positivity
    have hle : m ^ 2 + t ^ 2 ≤
        ‖((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)‖ := by
      have heq : ((c : ℂ) + (t : ℂ) * I) + 1 = ((c + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
        push_cast; ring
      rw [heq]
      exact sq_add_sq_le_norm_denom hm.le hc hc1 t
    exact norm_ne_zero_iff.mp (by linarith)
  have hpt : ∀ t : ℝ, ‖cesaroKernel y ((c : ℂ) + (t : ℂ) * I)‖ ≤
      y ^ (c + 1) * (1 / (m ^ 2 + t ^ 2)) := by
    intro t
    dsimp [cesaroKernel]
    rw [norm_div, norm_exp_log_mul hy]
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    rw [hre]
    have heq : ((c : ℂ) + (t : ℂ) * I) + 1 = ((c + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    rw [heq]
    have hden := sq_add_sq_le_norm_denom hm.le hc hc1 t
    have hpos : 0 < m ^ 2 + t ^ 2 := by positivity
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) hpos hden
  rcases integrable_inv_sq_add_sq hm with ⟨hint_base, hval_base⟩
  have hint_maj : Integrable (fun t : ℝ => y ^ (c + 1) * (1 / (m ^ 2 + t ^ 2))) :=
    hint_base.const_mul (y ^ (c + 1))
  have hint_f : Integrable (fun t : ℝ => cesaroKernel y ((c : ℂ) + (t : ℂ) * I)) :=
    hint_maj.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hint_f, ?_⟩
  calc (∫ t : ℝ, ‖cesaroKernel y ((c : ℂ) + (t : ℂ) * I)‖)
      ≤ ∫ t : ℝ, y ^ (c + 1) * (1 / (m ^ 2 + t ^ 2)) :=
        integral_mono hint_f.norm hint_maj hpt
    _ = y ^ (c + 1) * (Real.pi / m) := by rw [integral_const_mul, hval_base]
    _ = y ^ (c + 1) * Real.pi / m := by ring

/-! ### 2. Explicit symmetric integral of `1 / (c + i t)` -/

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ => (g x : ℂ)) (g' : ℂ) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hcont := Complex.continuous_ofReal.continuousAt (x := g') |>.tendsto
  refine (hcont.comp hg).congr fun u => ?_
  simp [smul_eq_mul]

private lemma integral_inv_const_add_I {c T : ℝ} (hc : c ≠ 0) :
    (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I)) =
      ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun t =>
    (Real.arctan (t / c) : ℂ) - (((1 / 2 : ℝ) * Real.log (c ^ 2 + t ^ 2) : ℝ) : ℂ) * I
  have hderiv : ∀ x ∈ uIcc (-T) T,
      HasDerivAt F ((1 : ℂ) / ((c : ℂ) + (x : ℂ) * I)) x := by
    intro x _
    have hc2_pos : 0 < c ^ 2 + x ^ 2 := by
      have : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      linarith [sq_nonneg x]
    have hd1 : HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (c ^ 2 + x ^ 2)) x := by
      have h0 := ((hasDerivAt_id x).div_const c).arctan
      refine h0.congr_deriv ?_
      dsimp only [id]
      field_simp [hc, hc2_pos.ne']
    have hd2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (c ^ 2 + t ^ 2))
        (x / (c ^ 2 + x ^ 2)) x := by
      have hpoly : HasDerivAt (fun t : ℝ => c ^ 2 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add (c ^ 2)
      have hlog := (hpoly.log hc2_pos.ne').const_mul (1 / 2 : ℝ)
      refine hlog.congr_deriv ?_
      ring
    have hdF : HasDerivAt F
        (((c / (c ^ 2 + x ^ 2) : ℝ) : ℂ) - ((x / (c ^ 2 + x ^ 2) : ℝ) : ℂ) * I) x :=
      (hasDerivAt_ofReal_comp hd1).sub ((hasDerivAt_ofReal_comp hd2).mul_const I)
    refine hdF.congr_deriv ?_
    have hne_c : (c : ℂ) + (x : ℂ) * I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      exact hc this
    have hc2C_ne : (c : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast hc2_pos.ne'
    apply eq_div_of_mul_eq hne_c
    push_cast
    field_simp [hc2C_ne]
    linear_combination -(x : ℂ) ^ 2 * Complex.I_sq
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    refine Continuous.div continuous_const (by fun_prop) fun t h0 => ?_
    have := congrArg Complex.re h0
    simp at this
    exact hc this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hneg_div : (-T) / c = -(T / c) := neg_div c T
  rw [hneg_div, Real.arctan_neg, neg_sq]
  push_cast
  ring

/-! ### 3. Evaluation of the single-term Cesàro Perron integral -/

private lemma cesaro_perron_single_term_of_le_one {y σ : ℝ} (hy : 0 < y) (hyle1 : y ≤ 1)
    (hσ : 0 < σ) :
    (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) = 0 := by
  have hint_σ : Integrable (fun t : ℝ => cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) :=
    (integrable_and_norm_cesaroKernel_vertical hy hσ (le_abs_self σ)
      (by rw [abs_of_pos (by linarith)]; linarith)).1
  have heq_R : ∀ R : ℝ, σ ≤ R →
      (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) =
      (∫ t : ℝ, cesaroKernel y ((R : ℂ) + (t : ℂ) * I)) := by
    intro R hσR
    have hR_pos : 0 < R := lt_of_lt_of_le hσ hσR
    have hint_R : Integrable (fun t : ℝ => cesaroKernel y ((R : ℂ) + (t : ℂ) * I)) :=
      (integrable_and_norm_cesaroKernel_vertical hy hR_pos (le_abs_self R)
        (by rw [abs_of_pos (by linarith)]; linarith)).1
    have htend_σ : Tendsto (fun T : ℝ => ∫ t in (-T)..T, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hint_σ tendsto_neg_atTop_atBot tendsto_id
    have htend_R : Tendsto (fun T : ℝ => ∫ t in (-T)..T, cesaroKernel y ((R : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (∫ t : ℝ, cesaroKernel y ((R : ℂ) + (t : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hint_R tendsto_neg_atTop_atBot tendsto_id
    have hdiff_tend : Tendsto (fun T : ℝ =>
        I * ((∫ t in (-T)..T, cesaroKernel y ((R : ℂ) + (t : ℂ) * I)) -
             (∫ t in (-T)..T, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 1 (2 * (R - σ + 1) / ε + 1), fun T hT => ?_⟩
      have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
      let z : ℂ := ⟨σ, -T⟩
      let w : ℂ := ⟨R, T⟩
      have hdiff_rect : DifferentiableOn ℂ (cesaroKernel y) ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
        unfold cesaroKernel
        refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
        have hx_mem : s.re ∈ [[σ, R]] := hs.1
        rw [Set.uIcc_of_le hσR] at hx_mem
        have hs_re : 0 < s.re := lt_of_lt_of_le hσ hx_mem.1
        refine mul_ne_zero (fun h0 => ?_) (fun h1 => ?_)
        · rw [h0] at hs_re; simp at hs_re
        · have := congrArg Complex.re h1; simp at this; linarith
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (cesaroKernel y) z w hdiff_rect
      simp only [z, w, smul_eq_mul, Complex.ofReal_neg] at hrect
      have hsub_eq : I * ((∫ t in (-T)..T, cesaroKernel y ((R : ℂ) + (t : ℂ) * I)) -
          (∫ t in (-T)..T, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))) =
          (∫ x in σ..R, cesaroKernel y ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in σ..R, cesaroKernel y ((x : ℂ) + -(T : ℂ) * I)) := by
        linear_combination hrect
      have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
          ‖∫ x in σ..R, cesaroKernel y ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
            (1 / T ^ 2) * |R - σ| := by
        intro sgn hsgn
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hσR] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le hσ hx.1.le
        dsimp [cesaroKernel]
        rw [norm_div, norm_exp_log_mul hy]
        have hre : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x := by simp
        rw [hre]
        have hy_le1 : y ^ (x + 1) ≤ 1 := Real.rpow_le_one hy.le hyle1 (by linarith)
        have hden1 : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
          simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
        have hden2 : T ≤ ‖((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) + 1‖ := by
          have := Complex.abs_im_le_norm (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) + 1)
          simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
        have hden : T ^ 2 ≤ ‖((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) *
            (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) + 1)‖ := by
          rw [norm_mul, sq]
          exact mul_le_mul hden1 hden2 hT_pos.le (norm_nonneg _)
        exact div_le_div₀ zero_le_one hy_le1 (sq_pos_of_pos hT_pos) hden
      rw [dist_zero_right, hsub_eq]
      have hh1 := hhoriz 1 (by norm_num)
      have hh2 := hhoriz (-1) (by norm_num)
      simp only [one_mul, neg_one_mul, Complex.ofReal_neg] at hh1 hh2
      rw [abs_of_nonneg (sub_nonneg.mpr hσR)] at hh1 hh2
      have htri : ‖(∫ x in σ..R, cesaroKernel y ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in σ..R, cesaroKernel y ((x : ℂ) + -(T : ℂ) * I))‖ ≤
          2 * (R - σ) / T ^ 2 := by
        have := norm_sub_le (∫ x in σ..R, cesaroKernel y ((x : ℂ) + (T : ℂ) * I))
          (∫ x in σ..R, cesaroKernel y ((x : ℂ) + -(T : ℂ) * I))
        have hrew : 2 * (1 / T ^ 2 * (R - σ)) = 2 * (R - σ) / T ^ 2 := by ring
        linarith
      have hT_big : 2 * (R - σ + 1) / ε < T := by
        have := le_trans (le_max_right _ _) hT; linarith
      have hT2_ge : T ≤ T ^ 2 := by nlinarith
      have hlt_ε : 2 * (R - σ) / T ^ 2 < ε := by
        rw [div_lt_iff₀ (sq_pos_of_pos hT_pos)]
        have h1 : 2 * (R - σ + 1) < T * ε := (div_lt_iff₀ hε).mp hT_big
        nlinarith [sub_nonneg.mpr hσR]
      exact lt_of_le_of_lt htri hlt_ε
    have hlim := tendsto_nhds_unique ((htend_R.sub htend_σ).const_mul I) hdiff_tend
    have hsub0 : (∫ t : ℝ, cesaroKernel y ((R : ℂ) + (t : ℂ) * I)) -
        (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) = 0 :=
      (mul_eq_zero.mp hlim).resolve_left Complex.I_ne_zero
    exact (sub_eq_zero.mp hsub0).symm
  by_contra hne
  have hnorm_pos : 0 < ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ :=
    norm_pos_iff.mpr hne
  let R : ℝ := max σ (Real.pi / ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ + 1)
  have hσR : σ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le hσ hσR
  have hR_gt : Real.pi / ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ < R := by
    have := le_max_right σ (Real.pi / ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ + 1)
    linarith
  have hb_R := (integrable_and_norm_cesaroKernel_vertical hy hR_pos (le_abs_self R)
    (by rw [abs_of_pos (by linarith)]; linarith)).2
  have hyR_le1 : y ^ (R + 1) ≤ 1 := Real.rpow_le_one hy.le hyle1 (by linarith)
  have hnorm_le : ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi / R := by
    rw [heq_R R hσR]
    calc ‖∫ t : ℝ, cesaroKernel y ((R : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ, ‖cesaroKernel y ((R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ y ^ (R + 1) * Real.pi / R := hb_R
      _ ≤ 1 * Real.pi / R :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyR_le1 Real.pi_pos.le) hR_pos.le
      _ = Real.pi / R := by ring
  have h1 : ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ * R ≤ Real.pi :=
    (le_div_iff₀ hR_pos).mp hnorm_le
  have h2 : Real.pi < R * ‖∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)‖ :=
    (div_lt_iff₀ hnorm_pos).mp hR_gt
  linarith

private lemma cesaro_perron_single_term_of_gt_one {y σ : ℝ} (hy1 : 1 < y) (hσ : 0 < σ) :
    (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) =
      ((2 * Real.pi * (y - 1) : ℝ) : ℂ) := by
  have hy : 0 < y := lt_trans zero_lt_one hy1
  have hint_σ : Integrable (fun t : ℝ => cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) :=
    (integrable_and_norm_cesaroKernel_vertical hy hσ (le_abs_self σ)
      (by rw [abs_of_pos (by linarith)]; linarith)).1
  let h : ℂ → ℂ := fun s => Complex.exp ((Real.log y : ℂ) * (s + 1))
  have hh_diff : Differentiable ℂ h := by dsimp [h]; fun_prop
  have hh0 : h 0 = (y : ℂ) := by
    dsimp [h]; simp [← Complex.ofReal_exp, Real.exp_log hy]
  have hhm1 : h (-1) = 1 := by dsimp [h]; simp
  let g : ℂ → ℂ := fun s => dslope h 0 s - dslope h (-1) s
  have hg_diff : Differentiable ℂ g := by
    have hd0 : DifferentiableOn ℂ (dslope h 0) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hh_diff.differentiableOn
    have hdm1 : DifferentiableOn ℂ (dslope h (-1)) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hh_diff.differentiableOn
    exact differentiableOn_univ.mp (hd0.sub hdm1)
  have hg_eq : ∀ s : ℂ, s ≠ 0 → s + 1 ≠ 0 →
      g s = cesaroKernel y s - ((y : ℂ) / s - 1 / (s + 1)) := by
    intro s hs0 hs1
    have hsm1 : s ≠ -1 := fun heq => hs1 (by rw [heq]; ring)
    dsimp [g, cesaroKernel]
    rw [dslope_of_ne h hs0, dslope_of_ne h hsm1, slope_def_field, slope_def_field,
      hh0, hhm1, sub_zero, sub_neg_eq_add]
    dsimp [h]
    field_simp [hs0, hs1]
    ring
  have harctan_pos : ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℝ => ((2 * Real.arctan (T / c) : ℝ) : ℂ)) atTop (𝓝 (Real.pi : ℂ)) := by
    intro c hc_pos
    have ht1 : Tendsto (fun T : ℝ => T / c) atTop atTop :=
      Tendsto.atTop_div_const hc_pos tendsto_id
    have ht2 : Tendsto (fun T : ℝ => 2 * Real.arctan (T / c)) atTop (𝓝 (2 * (Real.pi / 2))) :=
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ht1).const_mul 2
    have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hpi] at ht2
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht2
  have harctan_neg : ∀ c : ℝ, c < 0 →
      Tendsto (fun T : ℝ => ((2 * Real.arctan (T / c) : ℝ) : ℂ)) atTop (𝓝 (-(Real.pi : ℂ))) := by
    intro c hc_neg
    have h1 := harctan_pos (-c) (neg_pos.mpr hc_neg)
    have hcongr : (fun T : ℝ => ((2 * Real.arctan (T / c) : ℝ) : ℂ)) =
        (fun T : ℝ => -((2 * Real.arctan (T / (-c)) : ℝ) : ℂ)) := by
      ext T
      have : T / c = -(T / (-c)) := by rw [div_neg, neg_neg]
      rw [this, Real.arctan_neg]
      push_cast; ring
    rw [hcongr]
    exact h1.neg
  have hrel_R : ∀ R : ℝ, 2 ≤ R →
      (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) - ((2 * Real.pi * (y - 1) : ℝ) : ℂ) =
      (∫ t : ℝ, cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro R hR2
    have hmR_lt : -R < σ := by linarith
    have hRm1_pos : 0 < R - 1 := by linarith
    have hint_mR : Integrable (fun t : ℝ => cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I)) :=
      (integrable_and_norm_cesaroKernel_vertical hy hRm1_pos
        (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)).1
    have htend_kσ : Tendsto (fun T : ℝ => ∫ t in (-T)..T, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hint_σ tendsto_neg_atTop_atBot tendsto_id
    have htend_kmR : Tendsto (fun T : ℝ => ∫ t in (-T)..T, cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (∫ t : ℝ, cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hint_mR tendsto_neg_atTop_atBot tendsto_id
    have htend_gσ : Tendsto (fun T : ℝ => ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I))
        atTop (𝓝 ((∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) -
          ((Real.pi * (y - 1) : ℝ) : ℂ))) := by
      have hpt_eq : ∀ T : ℝ,
          (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I)) =
          (∫ t in (-T)..T, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) -
            ((y : ℂ) * ((2 * Real.arctan (T / σ) : ℝ) : ℂ) -
             ((2 * Real.arctan (T / (σ + 1)) : ℝ) : ℂ)) := by
        intro T
        have hcongr : ∀ t : ℝ, g ((σ : ℂ) + (t : ℂ) * I) =
            cesaroKernel y ((σ : ℂ) + (t : ℂ) * I) -
            ((y : ℂ) * ((1 : ℂ) / ((σ : ℂ) + (t : ℂ) * I)) -
             (1 : ℂ) / (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
          intro t
          have hs0 : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          have hs1 : ((σ : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          rw [hg_eq _ hs0 hs1]
          have hadd : ((σ : ℂ) + (t : ℂ) * I) + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
            push_cast; ring
          rw [hadd]; ring
        simp_rw [hcongr]
        have hi1 : IntervalIntegrable (fun t : ℝ => cesaroKernel y ((σ : ℂ) + (t : ℂ) * I))
            volume (-T) T := hint_σ.intervalIntegrable
        have hi2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * I))
            volume (-T) T := by
          refine Continuous.intervalIntegrable ?_ (-T) T
          refine Continuous.div continuous_const (by fun_prop) fun t h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        have hi3 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I))
            volume (-T) T := by
          refine Continuous.intervalIntegrable ?_ (-T) T
          refine Continuous.div continuous_const (by fun_prop) fun t h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        rw [intervalIntegral.integral_sub hi1 ((hi2.const_mul (y : ℂ)).sub hi3),
          intervalIntegral.integral_sub (hi2.const_mul (y : ℂ)) hi3,
          intervalIntegral.integral_const_mul,
          integral_inv_const_add_I hσ.ne',
          integral_inv_const_add_I (by linarith : σ + 1 ≠ 0)]
      simp_rw [hpt_eq]
      have hlim_sub := ((harctan_pos σ hσ).const_mul (y : ℂ)).sub
        (harctan_pos (σ + 1) (by linarith))
      have heq_lim : (y : ℂ) * (Real.pi : ℂ) - (Real.pi : ℂ) = ((Real.pi * (y - 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq_lim] at hlim_sub
      exact htend_kσ.sub hlim_sub
    have htend_gmR : Tendsto (fun T : ℝ => ∫ t in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I))
        atTop (𝓝 ((∫ t : ℝ, cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I)) -
          ((-(Real.pi * (y - 1)) : ℝ) : ℂ))) := by
      have hpt_eq : ∀ T : ℝ,
          (∫ t in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
          (∫ t in (-T)..T, cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I)) -
            ((y : ℂ) * ((2 * Real.arctan (T / (-R)) : ℝ) : ℂ) -
             ((2 * Real.arctan (T / (-R + 1)) : ℝ) : ℂ)) := by
        intro T
        have hcongr : ∀ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) =
            cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I) -
            ((y : ℂ) * ((1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)) -
             (1 : ℂ) / (((-R + 1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
          intro t
          have hs0 : ((-R : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          have hs1 : (((-R : ℝ) : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          rw [hg_eq _ hs0 hs1]
          have hadd : (((-R : ℝ) : ℂ) + (t : ℂ) * I) + 1 = ((-R + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
            push_cast; ring
          rw [hadd]; ring
        simp_rw [hcongr]
        have hi1 : IntervalIntegrable (fun t : ℝ => cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I))
            volume (-T) T := hint_mR.intervalIntegrable
        have hi2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * I))
            volume (-T) T := by
          refine Continuous.intervalIntegrable ?_ (-T) T
          refine Continuous.div continuous_const (by fun_prop) fun t h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        have hi3 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / (((-R + 1 : ℝ) : ℂ) + (t : ℂ) * I))
            volume (-T) T := by
          refine Continuous.intervalIntegrable ?_ (-T) T
          refine Continuous.div continuous_const (by fun_prop) fun t h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        rw [intervalIntegral.integral_sub hi1 ((hi2.const_mul (y : ℂ)).sub hi3),
          intervalIntegral.integral_sub (hi2.const_mul (y : ℂ)) hi3,
          intervalIntegral.integral_const_mul,
          integral_inv_const_add_I (by linarith : -R ≠ 0),
          integral_inv_const_add_I (by linarith : -R + 1 ≠ 0)]
      simp_rw [hpt_eq]
      have hlim_sub := ((harctan_neg (-R) (by linarith)).const_mul (y : ℂ)).sub
        (harctan_neg (-R + 1) (by linarith))
      have heq_lim : (y : ℂ) * (-(Real.pi : ℂ)) - (-(Real.pi : ℂ)) =
          ((-(Real.pi * (y - 1)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq_lim] at hlim_sub
      exact htend_kmR.sub hlim_sub
    have hdiff_tend : Tendsto (fun T : ℝ =>
        I * ((∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I)) -
             (∫ t in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C_num : ℝ := 2 * y ^ (σ + 1) + y + 1
      have hC_pos : 0 < C_num := by
        dsimp [C_num]; linarith [Real.rpow_pos_of_pos hy (σ + 1)]
      refine ⟨max 2 (2 * C_num * (σ + R + 1) / ε + 1), fun T hT => ?_⟩
      have hT2 : 2 ≤ T := le_trans (le_max_left _ _) hT
      have hT_pos : 0 < T := by linarith
      let z : ℂ := ⟨-R, -T⟩
      let w : ℂ := ⟨σ, T⟩
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
        hg_diff.differentiableOn
      simp only [z, w, smul_eq_mul, Complex.ofReal_neg] at hrect
      have hsub_eq : I * ((∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * I)) -
          (∫ t in (-T)..T, g (-(R : ℂ) + (t : ℂ) * I))) =
          (∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in (-R)..σ, g ((x : ℂ) + -(T : ℂ) * I)) := by
        linear_combination hrect
      have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
          ‖∫ x in (-R)..σ, g ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
            (C_num / T) * |σ - (-R)| := by
        intro sgn hsgn
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hmR_lt.le] at hx
        let s : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have hs_im : |s.im| = T := by
          dsimp [s]; simp [abs_mul, hsgn, abs_of_pos hT_pos]
        have hs_norm : T ≤ ‖s‖ := hs_im ▸ Complex.abs_im_le_norm s
        have hs1_norm : T ≤ ‖s + 1‖ := by
          have him1 : |(s + 1).im| = T := by simpa using hs_im
          exact him1 ▸ Complex.abs_im_le_norm (s + 1)
        have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hsm1 : s ≠ -1 := fun heq => by
          have : s + 1 = 0 := by rw [heq]; ring
          rw [this, norm_zero] at hs1_norm; linarith
        dsimp [g]
        rw [dslope_of_ne h hs0, dslope_of_ne h hsm1, slope_def_field, slope_def_field,
          hh0, hhm1, sub_zero, sub_neg_eq_add]
        have hhs : ‖h s‖ ≤ y ^ (σ + 1) := by
          dsimp [h]
          rw [norm_exp_log_mul hy]
          have hs_re : s.re = x := by dsimp [s]; simp
          rw [hs_re]
          exact Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith [hx.2])
        have hb1 : ‖(h s - (y : ℂ)) / s‖ ≤ (y ^ (σ + 1) + y) / T := by
          rw [norm_div]
          have hnum : ‖h s - (y : ℂ)‖ ≤ y ^ (σ + 1) + y := by
            refine (norm_sub_le _ _).trans ?_
            rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
            linarith
          exact div_le_div₀ (by positivity) hnum hT_pos hs_norm
        have hb2 : ‖(h s - 1) / (s + 1)‖ ≤ (y ^ (σ + 1) + 1) / T := by
          rw [norm_div]
          have hnum : ‖h s - 1‖ ≤ y ^ (σ + 1) + 1 := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one]; linarith
          exact div_le_div₀ (by positivity) hnum hT_pos hs1_norm
        have hsum_c : (y ^ (σ + 1) + y) / T + (y ^ (σ + 1) + 1) / T = C_num / T := by
          dsimp [C_num]; ring
        exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq hsum_c))
      rw [dist_zero_right]
      simp only [Complex.ofReal_neg]
      rw [hsub_eq]
      have hh1 := hhoriz 1 (by norm_num)
      have hh2 := hhoriz (-1) (by norm_num)
      simp only [one_mul, neg_one_mul, Complex.ofReal_neg] at hh1 hh2
      have habs_len : |σ - (-R)| = σ + R := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      rw [habs_len] at hh1 hh2
      have htri : ‖(∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in (-R)..σ, g ((x : ℂ) + -(T : ℂ) * I))‖ ≤
          2 * C_num * (σ + R) / T := by
        have := norm_sub_le (∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * I))
          (∫ x in (-R)..σ, g ((x : ℂ) + -(T : ℂ) * I))
        have hrew : 2 * ((C_num / T) * (σ + R)) = 2 * C_num * (σ + R) / T := by ring
        linarith
      have hT_big : 2 * C_num * (σ + R + 1) / ε < T := by
        have := le_trans (le_max_right _ _) hT; linarith
      have hlt_ε : 2 * C_num * (σ + R) / T < ε := by
        rw [div_lt_iff₀ hT_pos]
        have h1 : 2 * C_num * (σ + R + 1) < T * ε := (div_lt_iff₀ hε).mp hT_big
        nlinarith
      exact lt_of_le_of_lt htri hlt_ε
    have hlim := tendsto_nhds_unique ((htend_gσ.sub htend_gmR).const_mul I) hdiff_tend
    have hsub0 := (mul_eq_zero.mp hlim).resolve_left Complex.I_ne_zero
    push_cast at hsub0 ⊢
    linear_combination hsub0
  by_contra hne
  have hdiff_ne : (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi * (y - 1) : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  let D : ℝ := ‖(∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi * (y - 1) : ℝ) : ℂ)‖
  have hD_pos : 0 < D := norm_pos_iff.mpr hdiff_ne
  let R : ℝ := max 2 (Real.pi / D + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRm1_pos : 0 < R - 1 := by linarith
  have hRm1_gt : Real.pi / D < R - 1 := by
    have := le_max_right 2 (Real.pi / D + 2); linarith
  have hb_mR := (integrable_and_norm_cesaroKernel_vertical (c := -R) hy hRm1_pos
    (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)).2
  have hymR_le1 : y ^ (-R + 1) ≤ 1 := by
    calc y ^ (-R + 1) ≤ y ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)
      _ = 1 := Real.rpow_zero y
  have hD_le : D ≤ Real.pi / (R - 1) := by
    dsimp [D]
    rw [hrel_R R hR2]
    calc ‖∫ t : ℝ, cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ, ‖cesaroKernel y (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ y ^ (-R + 1) * Real.pi / (R - 1) := hb_mR
      _ ≤ 1 * Real.pi / (R - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hymR_le1 Real.pi_pos.le)
            hRm1_pos.le
      _ = Real.pi / (R - 1) := by ring
  have h1 : D * (R - 1) ≤ Real.pi := (le_div_iff₀ hRm1_pos).mp hD_le
  have h2 : Real.pi < (R - 1) * D := (div_lt_iff₀ hD_pos).mp hRm1_gt
  linarith

/-- **Single-Term Smooth Cesàro Perron Formula**:
For every `y > 0` and `σ > 0`,
`(2π)⁻¹ ∫_{-∞}^{∞} cesaroKernel y (σ + i t) dt = max(0, y - 1)`. -/
theorem cesaro_perron_single_term {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, cesaroKernel y ((σ : ℂ) + (t : ℂ) * I)) =
      ((max 0 (y - 1) : ℝ) : ℂ) := by
  by_cases hyle1 : y ≤ 1
  · rw [max_eq_left (by linarith), Complex.ofReal_zero,
      cesaro_perron_single_term_of_le_one hy hyle1 hσ, mul_zero]
  · push Not at hyle1
    rw [max_eq_right (by linarith), cesaro_perron_single_term_of_gt_one hyle1 hσ]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi_ne]

/-! ### 4. Smooth Cesàro Perron formula for Dirichlet series and rectangle contour shift -/

private lemma LSeriesSummable_add_mul_I {f : ℕ → ℂ} {σ : ℝ} (hsum : LSeriesSummable f (σ : ℂ))
    (t : ℝ) : LSeriesSummable f ((σ : ℂ) + (t : ℂ) * I) := by
  refine Summable.of_norm ?_
  have heq : (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + (t : ℂ) * I) n‖) =
      (fun n : ℕ => ‖LSeries.term f (σ : ℂ) n‖) := by
    ext n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  rw [heq]
  exact hsum.norm

private lemma term_mul_cesaroKernel_eq (f : ℕ → ℂ) {X : ℝ} (hX_pos : 0 < X)
    {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    LSeries.term f s n * cesaroKernel X s =
      (f n * (n : ℂ)) * cesaroKernel (X / (n : ℝ)) s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [LSeries.term, hn, ↓reduceIte, cesaroKernel]
  rw [Real.log_div hX_pos.ne' hn_pos.ne', Complex.cpow_def_of_ne_zero hnC_ne,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have hexp_n : ((n : ℝ) : ℂ) = Complex.exp (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hn_pos]
  have hrhs : Complex.exp ((Real.log (n : ℝ) : ℂ) * s) * ((n : ℝ) : ℂ) =
      Complex.exp ((Real.log (n : ℝ) : ℂ) * (s + 1)) := by
    conv_lhs => rhs; rw [hexp_n]
    rw [← Complex.exp_add]
    congr 1; ring
  have hsub_exp : Complex.exp (((Real.log X - Real.log (n : ℝ) : ℝ) : ℂ) * (s + 1)) =
      Complex.exp ((Real.log X : ℂ) * (s + 1)) /
        (Complex.exp ((Real.log (n : ℝ) : ℂ) * s) * ((n : ℝ) : ℂ)) := by
    rw [hrhs, ← Complex.exp_sub]
    congr 1; push_cast; ring
  rw [Complex.ofReal_natCast] at hsub_exp ⊢
  rw [hsub_exp]
  have he1 : Complex.exp ((Real.log (n : ℝ) : ℂ) * s) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hnC_ne, he1]

/-- **Smooth Cesàro Perron Formula for `LSeries`**:
For any `f : ℕ → ℂ`, `σ > 0` with `LSeriesSummable f (σ : ℂ)`, and `X ≥ 1`,
`∑_{n ∈ Icc 1 ⌊X⌋₊} (X - n) * f n = (2π)⁻¹ ∫_{-∞}^{∞} L f (σ + i t) * cesaroKernel X (σ + i t) dt`. -/
theorem cesaro_perron_LSeries (f : ℕ → ℂ) {σ X : ℝ} (hσ : 0 < σ) (hX : 1 ≤ X)
    (hsum : LSeriesSummable f (σ : ℂ)) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * f n) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, L f ((σ : ℂ) + (t : ℂ) * I) * cesaroKernel X ((σ : ℂ) + (t : ℂ) * I) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term f ((σ : ℂ) + (t : ℂ) * I) n * cesaroKernel X ((σ : ℂ) + (t : ℂ) * I)
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have : F 0 = fun _ => 0 := by ext t; simp [F, LSeries.term]
      rw [this]; exact integrable_zero _ _ _
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hcongr : F n = fun t : ℝ =>
          (f n * (n : ℂ)) * cesaroKernel (X / (n : ℝ)) ((σ : ℂ) + (t : ℂ) * I) := by
        ext t; exact term_mul_cesaroKernel_eq f hX_pos hn _
      rw [hcongr]
      exact (integrable_and_norm_cesaroKernel_vertical (div_pos hX_pos hn_pos) hσ
        (le_abs_self σ) (by rw [abs_of_pos (by linarith)]; linarith)).1.const_mul _
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term f (σ : ℂ) n‖) := hsum.norm
    let Ck : ℝ := ∫ t : ℝ, ‖cesaroKernel X ((σ : ℂ) + (t : ℂ) * I)‖
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (hsum_norm.mul_right Ck)
    have hnorm_term : ∀ t : ℝ,
        ‖LSeries.term f ((σ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term f (σ : ℂ) n‖ := by
      intro t
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp
    have heq_int : (∫ t : ℝ, ‖F n t‖) = ‖LSeries.term f (σ : ℂ) n‖ * Ck := by
      dsimp [F, Ck]
      simp_rw [norm_mul, hnorm_term]
      exact integral_const_mul _ _
    rw [heq_int]
  have hswap : (∑' n : ℕ, ∫ t : ℝ, F n t) = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hL_pull : (∫ t : ℝ, L f ((σ : ℂ) + (t : ℂ) * I) * cesaroKernel X ((σ : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, ∑' n : ℕ, F n t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp [LSeries, F]
    exact (((LSeriesSummable_add_mul_I hsum t).hasSum.mul_right
      (cesaroKernel X ((σ : ℂ) + (t : ℂ) * I))).tsum_eq).symm
  rw [hL_pull, ← hswap]
  have hterm_val : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F n t) =
        if n ∈ Finset.Icc 1 ⌊X⌋₊ then ((X - (n : ℝ) : ℝ) : ℂ) * f n else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : (∫ t : ℝ, F 0 t) = 0 := by
        have : F 0 = fun _ : ℝ => (0 : ℂ) := by ext t; simp [F, LSeries.term]
        rw [this, integral_zero ℝ ℂ]
      simp [h0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have hcongr : (∫ t : ℝ, F n t) =
          (f n * (n : ℂ)) * ∫ t : ℝ, cesaroKernel (X / (n : ℝ)) ((σ : ℂ) + (t : ℂ) * I) := by
        have : F n = fun t : ℝ =>
            (f n * (n : ℂ)) * cesaroKernel (X / (n : ℝ)) ((σ : ℂ) + (t : ℂ) * I) := by
          ext t; exact term_mul_cesaroKernel_eq f hX_pos hn0 _
        rw [this, integral_const_mul]
      rw [hcongr]
      have hrearr : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((f n * (n : ℂ)) * ∫ t : ℝ, cesaroKernel (X / (n : ℝ)) ((σ : ℂ) + (t : ℂ) * I)) =
          (f n * (n : ℂ)) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, cesaroKernel (X / (n : ℝ)) ((σ : ℂ) + (t : ℂ) * I)) := by ring
      rw [hrearr, cesaro_perron_single_term (div_pos hX_pos hn_pos) hσ]
      by_cases hn_le : n ≤ ⌊X⌋₊
      · have hmem : n ∈ Finset.Icc 1 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hn_le⟩
        simp only [hmem, ↓reduceIte]
        have hn_le_X : (n : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).mp hn_le
        have hdiv_ge1 : 0 ≤ X / (n : ℝ) - 1 := by
          rw [sub_nonneg, one_le_div hn_pos]; exact hn_le_X
        rw [max_eq_right hdiv_ge1]
        have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        push_cast
        field_simp [hnC_ne]
      · have hnot : n ∉ Finset.Icc 1 ⌊X⌋₊ := fun hm => hn_le (Finset.mem_Icc.mp hm).2
        simp only [hnot, ↓reduceIte]
        have hX_lt_n : X < (n : ℝ) := by
          by_contra hle; push Not at hle
          exact hn_le ((Nat.le_floor_iff hX_pos.le).mpr hle)
        have hdiv_le0 : X / (n : ℝ) - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hn_pos]; exact hX_lt_n.le
        rw [max_eq_left hdiv_le0, Complex.ofReal_zero, mul_zero]
  have hpi_ne : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simpa [hn] using (hterm_val n).symm
  · intro n hn
    have h0 : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F n t) = 0 := by
      simpa [hn] using hterm_val n
    exact (mul_eq_zero.mp h0).resolve_left hpi_ne

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hderiv : ∀ u ∈ uIcc 0 x, HasDerivAt Real.arctan ((1 + u ^ 2)⁻¹) u :=
    fun u _ => Real.hasDerivAt_arctan' u
  have hint : IntervalIntegrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume 0 x :=
    integrable_inv_one_add_sq.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [Real.arctan_zero, sub_zero] at hftc
  have hle : ‖∫ u : ℝ in (0 : ℝ)..x, (1 + u ^ 2)⁻¹‖ ≤ 1 * |x - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
  rw [hftc, sub_zero, one_mul, abs_of_nonneg hx,
    Real.norm_of_nonneg (Real.arctan_nonneg.mpr hx)] at hle
  exact hle

private lemma integral_compl_inv_one_add_sq_le {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹) ≤ 2 / T := by
  have hcompl := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc
    integrable_inv_one_add_sq
  have hIoc : (∫ t : ℝ in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹) = 2 * Real.arctan T := by
    rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -T) (b := T)
      (fun u _ => Real.hasDerivAt_arctan' u) integrable_inv_one_add_sq.intervalIntegrable
    rw [hftc, Real.arctan_neg]; ring
  rw [hIoc, integral_univ_inv_one_add_sq] at hcompl
  have heq : (∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹) = 2 * (Real.pi / 2 - Real.arctan T) := by
    linarith
  rw [heq, ← Real.arctan_inv_of_pos hT, div_eq_mul_inv]
  linarith [arctan_le_self_of_nonneg (inv_nonneg.mpr hT.le)]

/-- **Holomorphic Rectangle Contour-Shift Bound for Cesàro Sums**:
If `LSeriesSummable f (σ₀ : ℂ)` (`1 < σ₀ ≤ 2`) with `∑' n, ‖LSeries.term f (σ₀ : ℂ) n‖ ≤ S₀`, and
`G : ℂ → ℂ` agrees with `L f` on `Re(s) = σ₀`, is `DifferentiableOn ℂ` on `[σ₁, σ₀] × [-T, T]`
(`1 / 2 ≤ σ₁ ≤ σ₀`, `2 ≤ T`), and satisfies `‖G s‖ ≤ B` on that rectangle, then for every `X ≥ 1`:
`‖∑_{1 ≤ n ≤ ⌊X⌋₊} (X - n) f(n)‖ ≤ B * X ^ (σ₁ + 1) + (S₀ + B) * X ^ (σ₀ + 1) / T`. -/
theorem holomorphic_cesaro_contour_bound (f : ℕ → ℂ) (G : ℂ → ℂ)
    {σ₁ σ₀ T X S₀ B : ℝ}
    (hσ₁_lo : 1 / 2 ≤ σ₁) (hσ₁_hi : σ₁ ≤ σ₀) (hσ₀_gt1 : 1 < σ₀) (hσ₀_hi : σ₀ ≤ 2)
    (hT : 2 ≤ T) (hX : 1 ≤ X) (hS₀_nn : 0 ≤ S₀) (hB_nn : 0 ≤ B)
    (hsum : LSeriesSummable f (σ₀ : ℂ))
    (hS₀ : (∑' n : ℕ, ‖LSeries.term f (σ₀ : ℂ) n‖) ≤ S₀)
    (hGL : ∀ t : ℝ, G ((σ₀ : ℂ) + (t : ℂ) * I) = L f ((σ₀ : ℂ) + (t : ℂ) * I))
    (hG_diff : DifferentiableOn ℂ G ([[σ₁, σ₀]] ×ℂ [[-T, T]]))
    (hG_bound : ∀ s ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]], ‖G s‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * f n‖ ≤
      B * X ^ (σ₁ + 1) + (S₀ + B) * X ^ (σ₀ + 1) / T := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hT_pos : 0 < T := by linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hσ₁_pos : 0 < σ₁ := by linarith
  rw [cesaro_perron_LSeries f hσ₀_pos hX hsum, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  let J : ℝ → ℂ := fun t => L f ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)
  have hJ_bound : ∀ t : ℝ, ‖J t‖ ≤ S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹ := by
    intro t
    dsimp [J, cesaroKernel]
    rw [norm_mul, norm_div, norm_exp_log_mul hX_pos]
    have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
    rw [hre]
    have hL_le : ‖L f ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ S₀ := by
      dsimp [LSeries]
      have hsum_t : Summable (fun n : ℕ => ‖LSeries.term f ((σ₀ : ℂ) + (t : ℂ) * I) n‖) :=
        (LSeriesSummable_add_mul_I hsum t).norm
      refine (norm_tsum_le_tsum_norm hsum_t).trans ?_
      have heq_n : (fun n : ℕ => ‖LSeries.term f ((σ₀ : ℂ) + (t : ℂ) * I) n‖) =
          (fun n : ℕ => ‖LSeries.term f (σ₀ : ℂ) n‖) := by
        ext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
      rw [heq_n]; exact hS₀
    have heq1 : ((σ₀ : ℂ) + (t : ℂ) * I) + 1 = ((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    rw [heq1]
    have hden : 1 + t ^ 2 ≤
        ‖((σ₀ : ℂ) + (t : ℂ) * I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      have := sq_add_sq_le_norm_denom (m := 1) zero_le_one
        (by rw [abs_of_pos hσ₀_pos]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith) t
      simpa using this
    calc ‖L f ((σ₀ : ℂ) + (t : ℂ) * I)‖ *
          (X ^ (σ₀ + 1) / ‖((σ₀ : ℂ) + (t : ℂ) * I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖)
        ≤ S₀ * (X ^ (σ₀ + 1) / (1 + t ^ 2)) :=
          mul_le_mul hL_le
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hden)
            (by positivity) hS₀_nn
      _ = S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹ := by ring
  have hJ_meas : AEStronglyMeasurable J volume := by
    have hFn_meas : ∀ N : ℕ, AEStronglyMeasurable
        (fun t : ℝ => (∑ n ∈ Finset.range N, LSeries.term f ((σ₀ : ℂ) + (t : ℂ) * I) n) *
          cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) volume := by
      intro N
      refine Continuous.aestronglyMeasurable (Continuous.mul ?_ ?_)
      · refine continuous_finsetSum _ fun n _ => ?_
        by_cases hn : n = 0
        · subst hn; simp only [LSeries.term, ↓reduceIte]; exact continuous_const
        · simp only [LSeries.term, hn, ↓reduceIte]
          have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          have hcongr : (fun t : ℝ => f n / (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) =
              fun t : ℝ => f n / Complex.exp (Complex.log (n : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero hnC_ne]
          rw [hcongr]
          exact Continuous.div continuous_const (by fun_prop) (fun _ => Complex.exp_ne_zero _)
      · exact (integrable_and_norm_cesaroKernel_vertical hX_pos hσ₀_pos (le_abs_self σ₀)
          (by rw [abs_of_pos (by linarith)]; linarith)).1.1 |> fun _ => by
          dsimp [cesaroKernel]
          refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
          refine mul_ne_zero (fun h0 => ?_) (fun h1 => ?_)
          · have := congrArg Complex.re h0; simp at this; linarith
          · have := congrArg Complex.re h1; simp at this; linarith
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hFn_meas
      (Eventually.of_forall fun t => ?_)
    dsimp [J, LSeries]
    exact ((LSeriesSummable_add_mul_I hsum t).hasSum.tendsto_sum_nat).mul_const _
  have hJ_maj : Integrable (fun t : ℝ => S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (S₀ * X ^ (σ₀ + 1))
  have hJ_int : Integrable J :=
    hJ_maj.mono' hJ_meas (Eventually.of_forall hJ_bound)
  -- Split ∫ J into [-T, T] and complement.
  have hsplit : (∫ t : ℝ, J t) =
      (∫ t in (-T)..T, J t) + (∫ t in (Set.Ioc (-T) T)ᶜ, J t) := by
    have h1 := (integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hJ_int).symm
    rwa [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at h1
  have htail_norm : ‖∫ t in (Set.Ioc (-T) T)ᶜ, J t‖ ≤ 2 * S₀ * X ^ (σ₀ + 1) / T := by
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, J t‖
        ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖J t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹ :=
          integral_mono hJ_int.norm.integrableOn hJ_maj.integrableOn hJ_bound
      _ = S₀ * X ^ (σ₀ + 1) * ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ ≤ S₀ * X ^ (σ₀ + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left (integral_compl_inv_one_add_sq_le hT_pos) (by positivity)
      _ = 2 * S₀ * X ^ (σ₀ + 1) / T := by ring
  -- Shift [-T, T] across rectangle [σ₁, σ₀] × [-T, T] for K(s) = G(s) * cesaroKernel X s.
  let K : ℂ → ℂ := fun s => G s * cesaroKernel X s
  have hJK : (∫ t in (-T)..T, J t) = ∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [J, K]; rw [hGL t]
  let z : ℂ := ⟨σ₁, -T⟩
  let w : ℂ := ⟨σ₀, T⟩
  have hK_diff : DifferentiableOn ℂ K ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    change DifferentiableOn ℂ (fun s => G s * cesaroKernel X s) ([[σ₁, σ₀]] ×ℂ [[-T, T]])
    refine hG_diff.mul ?_
    unfold cesaroKernel
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
    have hx : s.re ∈ [[σ₁, σ₀]] := hs.1
    rw [Set.uIcc_of_le hσ₁_hi] at hx
    have hs_pos : 0 < s.re := lt_of_lt_of_le hσ₁_pos hx.1
    refine mul_ne_zero (fun h0 => ?_) (fun h1 => ?_)
    · rw [h0] at hs_pos; simp at hs_pos
    · have := congrArg Complex.re h1; simp at this; linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn K z w hK_diff
  simp only [z, w, smul_eq_mul, Complex.ofReal_neg] at hrect
  have hK_shift : I * (∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I)) =
      I * (∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)) +
      (∫ x in σ₁..σ₀, K ((x : ℂ) + (T : ℂ) * I)) -
      (∫ x in σ₁..σ₀, K ((x : ℂ) + -(T : ℂ) * I)) := by
    linear_combination hrect
  -- Left edge bound on Re(s) = σ₁ ≥ 1 / 2.
  have hleft_norm : ‖∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      B * X ^ (σ₁ + 1) * (2 * Real.pi) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    rcases integrable_inv_sq_add_sq (by norm_num : (0 : ℝ) < 1 / 2) with ⟨hint_half, hval_half⟩
    have hpt_left : ∀ t ∈ Set.Ioc (-T) T,
        ‖K ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by
      intro t ht
      have hs_mem : (σ₁ : ℂ) + (t : ℂ) * I ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]] := by
        constructor
        · rw [Set.uIcc_of_le hσ₁_hi]; simp [hσ₁_hi]
        · rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; simp [ht.1.le, ht.2]
      dsimp [K, cesaroKernel]
      rw [norm_mul, norm_div, norm_exp_log_mul hX_pos]
      have hre : ((σ₁ : ℂ) + (t : ℂ) * I).re = σ₁ := by simp
      rw [hre]
      have heq1 : ((σ₁ : ℂ) + (t : ℂ) * I) + 1 = ((σ₁ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
        push_cast; ring
      rw [heq1]
      have hden := sq_add_sq_le_norm_denom (m := 1 / 2) (by norm_num)
        (by rw [abs_of_pos hσ₁_pos]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith) t
      calc ‖G ((σ₁ : ℂ) + (t : ℂ) * I)‖ *
            (X ^ (σ₁ + 1) / ‖((σ₁ : ℂ) + (t : ℂ) * I) * (((σ₁ + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖)
          ≤ B * (X ^ (σ₁ + 1) / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
            mul_le_mul (hG_bound _ hs_mem)
              (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hden)
              (by positivity) hB_nn
        _ = B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by ring
    have hK_cont_left : ContinuousOn (fun t : ℝ => K ((σ₁ : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      refine hK_diff.continuousOn.comp (by fun_prop) fun t ht => ?_
      constructor
      · rw [Set.uIcc_of_le hσ₁_hi]; simp [hσ₁_hi]
      · rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; simpa using ht
    have hK_int_Ioc : IntegrableOn (fun t : ℝ => ‖K ((σ₁ : ℂ) + (t : ℂ) * I)‖) (Set.Ioc (-T) T) :=
      (hK_cont_left.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ‖∫ t in Set.Ioc (-T) T, K ((σ₁ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in Set.Ioc (-T) T, ‖K ((σ₁ : ℂ) + (t : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (-T) T, B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
          setIntegral_mono_on hK_int_Ioc (hint_half.const_mul _).integrableOn measurableSet_Ioc hpt_left
      _ ≤ ∫ t : ℝ, B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
          setIntegral_le_integral (hint_half.const_mul _) (Eventually.of_forall fun _ => by positivity)
      _ = B * X ^ (σ₁ + 1) * (Real.pi / (1 / 2 : ℝ)) := by
          rw [integral_const_mul, hval_half]
      _ = B * X ^ (σ₁ + 1) * (2 * Real.pi) := by ring
  -- Top & bottom horizontal edges t = ±T, x ∈ [σ₁, σ₀].
  have hhoriz_norm : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ x in σ₁..σ₀, K ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        2 * B * X ^ (σ₀ + 1) / T ^ 2 := by
    intro sgn hsgn
    have h1 : ‖∫ x in σ₁..σ₀, K ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        (B * X ^ (σ₀ + 1) / T ^ 2) * |σ₀ - σ₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hσ₁_hi] at hx
      let s : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I
      have hs_mem : s ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]] := by
        constructor
        · rw [Set.uIcc_of_le hσ₁_hi]; dsimp [s]; simp [hx.1.le, hx.2]
        · rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; dsimp [s]; simp
          have : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
          exact abs_le.mp (le_of_eq this)
      dsimp [K, cesaroKernel]
      rw [norm_mul, norm_div, norm_exp_log_mul hX_pos]
      have hre : s.re = x := by dsimp [s]; simp
      rw [hre]
      have hX_pow : X ^ (x + 1) ≤ X ^ (σ₀ + 1) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith [hx.2])
      have hden1 : T ≤ ‖s‖ := by
        have him : |s.im| = T := by dsimp [s]; simp [abs_mul, hsgn, abs_of_pos hT_pos]
        exact him ▸ Complex.abs_im_le_norm s
      have hden2 : T ≤ ‖s + 1‖ := by
        have him : |(s + 1).im| = T := by dsimp [s]; simp [abs_mul, hsgn, abs_of_pos hT_pos]
        exact him ▸ Complex.abs_im_le_norm (s + 1)
      have hden : T ^ 2 ≤ ‖s * (s + 1)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul hden1 hden2 hT_pos.le (norm_nonneg _)
      calc ‖G s‖ * (X ^ (x + 1) / ‖s * (s + 1)‖)
          ≤ B * (X ^ (σ₀ + 1) / T ^ 2) :=
            mul_le_mul (hG_bound s hs_mem)
              (div_le_div₀ (Real.rpow_nonneg hX_pos.le _) hX_pow (sq_pos_of_pos hT_pos) hden)
              (by positivity) hB_nn
        _ = B * X ^ (σ₀ + 1) / T ^ 2 := by ring
    refine h1.trans ?_
    have hlen : |σ₀ - σ₁| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hσ₁_hi)]; linarith
    calc (B * X ^ (σ₀ + 1) / T ^ 2) * |σ₀ - σ₁|
        ≤ (B * X ^ (σ₀ + 1) / T ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * B * X ^ (σ₀ + 1) / T ^ 2 := by ring
  have hh_top := hhoriz_norm 1 (by norm_num)
  have hh_bot := hhoriz_norm (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, Complex.ofReal_neg] at hh_top hh_bot
  have hmid_norm : ‖∫ t in (-T)..T, J t‖ ≤
      B * X ^ (σ₁ + 1) * (2 * Real.pi) + 2 * B * X ^ (σ₀ + 1) / T := by
    rw [hJK]
    have hI_norm : ‖∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I)‖ =
        ‖I * (∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I))‖ := by
      rw [norm_mul, norm_I, one_mul]
    rw [hI_norm, hK_shift]
    have htri1 := norm_sub_le
      (I * (∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)) +
        (∫ x in σ₁..σ₀, K ((x : ℂ) + (T : ℂ) * I)))
      (∫ x in σ₁..σ₀, K ((x : ℂ) + -(T : ℂ) * I))
    have htri2 := norm_add_le
      (I * (∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)))
      (∫ x in σ₁..σ₀, K ((x : ℂ) + (T : ℂ) * I))
    rw [norm_mul, norm_I, one_mul] at htri2
    have h4T2 : 4 * B * X ^ (σ₀ + 1) / T ^ 2 ≤ 2 * B * X ^ (σ₀ + 1) / T := by
      have hdiv : 2 / T ≤ 1 := (div_le_one hT_pos).mpr hT
      have hid : 4 * B * X ^ (σ₀ + 1) / T ^ 2 = (2 * B * X ^ (σ₀ + 1) / T) * (2 / T) := by
        field_simp [hT_pos.ne']; ring
      rw [hid]
      exact mul_le_of_le_one_right (by positivity) hdiv
    have hsum2 : 2 * B * X ^ (σ₀ + 1) / T ^ 2 + 2 * B * X ^ (σ₀ + 1) / T ^ 2 =
        4 * B * X ^ (σ₀ + 1) / T ^ 2 := by ring
    linarith
  have htot_J : ‖∫ t : ℝ, J t‖ ≤
      B * X ^ (σ₁ + 1) * (2 * Real.pi) + 2 * (S₀ + B) * X ^ (σ₀ + 1) / T := by
    rw [hsplit]
    have htri := norm_add_le (∫ t in (-T)..T, J t) (∫ t in (Set.Ioc (-T) T)ᶜ, J t)
    have hcomb : 2 * B * X ^ (σ₀ + 1) / T + 2 * S₀ * X ^ (σ₀ + 1) / T =
        2 * (S₀ + B) * X ^ (σ₀ + 1) / T := by ring
    linarith
  have hpi_ge1 : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  have hdiv_pi : (1 / (2 * Real.pi)) * (2 * (S₀ + B) * X ^ (σ₀ + 1) / T) ≤
      (S₀ + B) * X ^ (σ₀ + 1) / T := by
    have h1 : (1 / (2 * Real.pi)) * 2 ≤ 1 := by
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hid : (1 / (2 * Real.pi)) * (2 * (S₀ + B) * X ^ (σ₀ + 1) / T) =
        ((1 / (2 * Real.pi)) * 2) * ((S₀ + B) * X ^ (σ₀ + 1) / T) := by ring
    rw [hid]
    exact mul_le_of_le_one_left (by positivity) h1
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, J t‖
      ≤ (1 / (2 * Real.pi)) *
          (B * X ^ (σ₁ + 1) * (2 * Real.pi) + 2 * (S₀ + B) * X ^ (σ₀ + 1) / T) :=
        mul_le_mul_of_nonneg_left htot_J (by positivity)
    _ = B * X ^ (σ₁ + 1) + (1 / (2 * Real.pi)) * (2 * (S₀ + B) * X ^ (σ₀ + 1) / T) := by
        have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi_ne]
    _ ≤ B * X ^ (σ₁ + 1) + (S₀ + B) * X ^ (σ₀ + 1) / T := by linarith

end TruthMines.UnconditionalPrimeGaps
