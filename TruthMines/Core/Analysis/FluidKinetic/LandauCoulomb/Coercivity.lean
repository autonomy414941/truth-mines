module

public import TruthMines.Core.Analysis.CompactTests
public import TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb.HTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Desvillettes–Villani coercive bounds for the 3D Landau–Coulomb operator

This module establishes quantitative coercivity bounds controlled by mass, energy, and entropy
bounds for the 3D Landau–Coulomb operator across the full physical range `γ ∈ [-3, 1]` (including
true Coulomb `γ = -3`, Maxwell molecules `γ = 0`, and hard potentials `γ ∈ (0, 1]`):

* **Entropy non-concentration** (`nonconcentration_ball_diff`): uniform lower mass bounds on balls
  minus sets of small Lebesgue measure, using the elementary inequality
  `x log x + x ‖v‖² ≥ x - exp(-‖v‖²)`.
* **Desvillettes–Villani (2000, Part I, Proposition 4)** (`dv_matrix_coercivity_anisotropic`,
  `dv_matrix_coercivity_isotropic`, and their `lintegral` versions): for any `γ ∈ [-3, 1]` and
  any nonnegative density `f` with `M₀ ≤ mass f`, `energy f ≤ E₀`, `entropy f ≤ H₀`,
  `ξᵀ (a^γ * f)(v) ξ ≥ C (1 + ‖v‖)^γ (‖ξ_∥‖² + (1 + ‖v‖)² ‖ξ_⊥‖²) ≥ C (1 + ‖v‖)^γ ‖ξ‖²`,
  with an explicit `C = dvCoercivityConst M₀ E₀ H₀ γ > 0`.
* **Weighted Fisher-information coercivity for soft and Coulomb potentials (`γ ∈ [-3, 0]`)**
  (`dv_fisher_coercivity_soft_coulomb`): explicit constants `C₁ > 0, C₂ ≥ 0` depending only on
  `(M₀, M₁, E₀, H₀, γ)` such that
  `C₁ ∫ (1 + ‖v‖²)^(γ/2) ‖∇f(v)‖² / f(v) dv - C₂ ≤ D_L^γ(f)`.
* **Weighted Fisher-information coercivity for hard potentials (`γ ∈ [0, 1]`)**
  (`landau_dissipation_eq_convolved_sub_drift`, `dv_fisher_coercivity_hard`): exact divergence-form
  identity and explicit coercive lower bound via Proposition 4.
* **Sharp zero-deficit coercivity for Maxwell molecules (`γ = 0`)**
  (`dv_maxwell_fisher_coercivity`, Desvillettes–Villani 2000, Part II, Theorem 1):
  `(mass f · c_Θ / 2) · (I(f) - 3 · mass f / temperature f) ≤ D_L^0(f)`.

## References

* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part I: Existence, uniqueness and smoothness*, Comm. Partial Differential Equations
  25 (2000), 179–259 (Proposition 4).
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part II: H-theorem and applications*, Comm. Partial Differential Equations
  25 (2000), 261–298 (Theorem 1).
* L. Desvillettes, *Entropy dissipation estimates for the Landau equation in the Coulomb case and
  applications*, J. Funct. Anal. 269 (2015), 1359–1403.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology
open scoped RealInnerProductSpace Matrix ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb

/-! ### Macroscopic functionals and Fisher information -/

/-- Second velocity moment `∫ ‖v‖² f(v) dv`. -/
def energy (f : V3 → ℝ) : ℝ := ∫ v : V3, ‖v‖ ^ 2 * f v

/-- Boltzmann physical entropy `∫ f(v) log f(v) dv`. -/
def entropy (f : V3 → ℝ) : ℝ := ∫ v : V3, f v * Real.log (f v)

/-- Quadratic form of the convolved Landau diffusion matrix `(a^γ * f)(v)`. -/
def convolvedLandauQuadForm (γ : ℝ) (f : V3 → ℝ) (v ξ : V3) : ℝ :=
  ∫ w : V3, landauQuadForm γ (v - w) ξ * f w

/-- Weighted Fisher information `∫ (1 + ‖v‖²)^(γ/2) ‖∇f(v)‖² / f(v) dv`. -/
def weightedFisherInfo (γ : ℝ) (f : V3 → ℝ) : ℝ :=
  ∫ v : V3, (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v)

/-- Unweighted Fisher information `∫ ‖∇f(v)‖² / f(v) dv`. -/
def fisherInfo (f : V3 → ℝ) : ℝ :=
  ∫ v : V3, ‖gradient f v‖ ^ 2 / f v

/-- Relative Fisher information `I(f | M_f) = I(f) - 3 m(f) / T(f)`. -/
def relativeFisherInfo (f : V3 → ℝ) : ℝ :=
  fisherInfo f - 3 * mass f / temperature f

theorem weightedFisherInfo_zero (f : V3 → ℝ) : weightedFisherInfo 0 f = fisherInfo f := by
  simp [weightedFisherInfo, fisherInfo]

theorem norm_sq_gradient_div_eq_mul_log {f : V3 → ℝ} {v : V3}
    (hf : DifferentiableAt ℝ f v) (hpos : 0 < f v) :
    ‖gradient f v‖ ^ 2 / f v = f v * ‖gradient (fun w => Real.log (f w)) v‖ ^ 2 := by
  rw [gradient_log_eq hf hpos.ne', norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg hpos.le]
  have hne : f v ≠ 0 := hpos.ne'
  field_simp

theorem norm_sq_gradient_div_eq_four_sqrt {f : V3 → ℝ} {v : V3}
    (hf : DifferentiableAt ℝ f v) (hpos : 0 < f v) :
    ‖gradient f v‖ ^ 2 / f v = 4 * ‖gradient (fun w => Real.sqrt (f w)) v‖ ^ 2 := by
  have hsqrt : HasGradientAt (fun w => Real.sqrt (f w))
      ((2 * Real.sqrt (f v))⁻¹ • gradient f v) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt v hf.hasGradientAt.hasFDerivAt
    refine hd.congr_fderiv ?_
    rw [map_smul, one_div]
  rw [hsqrt.gradient, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (f v)), inv_pow, mul_pow,
    Real.sq_sqrt hpos.le]
  have hne : f v ≠ 0 := hpos.ne'
  field_simp
  ring

theorem weightedFisherInfo_nonneg (γ : ℝ) {f : V3 → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ weightedFisherInfo γ f :=
  integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (div_nonneg (sq_nonneg _) (hf v))

theorem fisherInfo_nonneg {f : V3 → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ fisherInfo f :=
  integral_nonneg fun v => div_nonneg (sq_nonneg _) (hf v)

/-! ### Smooth compactly supported radial cutoff and integration by parts -/

/-- Explicit `C¹` transition function equal to `1` on `(-∞, 1]` and `0` on `[2, ∞)`. -/
def cut1D (t : ℝ) : ℝ :=
  if t ≤ 1 then 1
  else if 2 ≤ t then 0
  else 1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3

/-- Derivative of `cut1D`. -/
def cut1DDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then 0
  else if 2 ≤ t then 0
  else -6 * (t - 1) + 6 * (t - 1) ^ 2

theorem cut1D_of_le_one {t : ℝ} (ht : t ≤ 1) : cut1D t = 1 := ite_eq_left ht

theorem cut1D_of_two_le {t : ℝ} (ht : 2 ≤ t) : cut1D t = 0 := by
  unfold cut1D
  rw [ite_eq_right (by linarith), ite_eq_left ht]

theorem cut1D_nonneg (t : ℝ) : 0 ≤ cut1D t := by
  unfold cut1D
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    have e : 1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3 = (2 - t) ^ 2 * (2 * t - 1) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) (by linarith)

theorem cut1D_le_one (t : ℝ) : cut1D t ≤ 1 := by
  unfold cut1D
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    have e : 1 - (1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3) = (t - 1) ^ 2 * (5 - 2 * t) := by ring
    nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by linarith : 0 ≤ 5 - 2 * t)]

theorem abs_cut1DDeriv_le (t : ℝ) : |cut1DDeriv t| ≤ 2 := by
  unfold cut1DDeriv
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 3 / 2)]

theorem cut1DDeriv_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : cut1DDeriv t = 0 :=
  ite_eq_left ht.le

theorem cut1DDeriv_eq_zero_of_two_lt {t : ℝ} (ht : 2 < t) : cut1DDeriv t = 0 := by
  unfold cut1DDeriv
  rw [ite_eq_right (by linarith), ite_eq_left ht.le]

theorem hasDerivAt_cut1D (t : ℝ) : HasDerivAt cut1D (cut1DDeriv t) t := by
  let p : ℝ → ℝ := fun x => 1 - 3 * (x - 1) ^ 2 + 2 * (x - 1) ^ 3
  have hp : ∀ x : ℝ, HasDerivAt p (-6 * (x - 1) + 6 * (x - 1) ^ 2) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h1 := ((hsub.pow 2).const_mul 3).const_sub 1
    have h2 := (hsub.pow 3).const_mul 2
    convert h1.add h2 using 1
    ring
  by_cases hlt1 : t < 1
  · rw [cut1DDeriv_eq_zero_of_lt_one hlt1]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    exact cut1D_of_le_one hx.le
  by_cases hgt2 : 2 < t
  · rw [cut1DDeriv_eq_zero_of_two_lt hgt2]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt2] with x hx
    exact cut1D_of_two_le hx.le
  by_cases h1 : t = 1
  · subst h1
    have hderiv0 : cut1DDeriv 1 = 0 := by simp [cut1DDeriv]
    rw [hderiv0, hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (by positivity : 0 < ε / 5)))] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    have hs1 : |s| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hsε : |s| < ε / 5 := lt_of_lt_of_le hs (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs]
    by_cases h0 : s = 0
    · simp [h0, hε]
    by_cases hle : s ≤ 0
    · rw [cut1D_of_le_one (by linarith), cut1D_of_le_one le_rfl, sub_self, smul_zero, abs_zero]
      exact hε
    · push Not at hle
      have hs2 : 1 + s < 2 := by linarith [(abs_lt.1 hs1).2]
      have hval : cut1D (1 + s) = 1 - 3 * s ^ 2 + 2 * s ^ 3 := by
        unfold cut1D
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
        ring
      rw [hval, cut1D_of_le_one le_rfl, smul_eq_mul]
      have e : s⁻¹ * (1 - 3 * s ^ 2 + 2 * s ^ 3 - 1) = -3 * s + 2 * s ^ 2 := by field_simp; ring
      rw [e]
      have : |-3 * s + 2 * s ^ 2| ≤ 5 * |s| := by
        calc |-3 * s + 2 * s ^ 2| ≤ |-3 * s| + |2 * s ^ 2| := abs_add_le _ _
          _ = 3 * |s| + 2 * |s| * |s| := by
              rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
                abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sq, abs_mul, mul_assoc]
          _ ≤ 3 * |s| + 2 * |s| * 1 := by gcongr
          _ = 5 * |s| := by ring
      linarith
  by_cases h2 : t = 2
  · subst h2
    have hderiv0 : cut1DDeriv 2 = 0 := by simp [cut1DDeriv]
    rw [hderiv0, hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (by positivity : 0 < ε / 5)))] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    have hs1 : |s| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hsε : |s| < ε / 5 := lt_of_lt_of_le hs (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs]
    by_cases h0 : s = 0
    · simp [h0, hε]
    by_cases hge : 0 ≤ s
    · rw [cut1D_of_two_le (by linarith), cut1D_of_two_le le_rfl, sub_self, smul_zero, abs_zero]
      exact hε
    · push Not at hge
      have hgt1 : 1 < 2 + s := by linarith [(abs_lt.1 hs1).1]
      have hval : cut1D (2 + s) = 3 * s ^ 2 + 2 * s ^ 3 := by
        unfold cut1D
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
        ring
      rw [hval, cut1D_of_two_le le_rfl, sub_zero, smul_eq_mul]
      have e : s⁻¹ * (3 * s ^ 2 + 2 * s ^ 3) = 3 * s + 2 * s ^ 2 := by field_simp
      rw [e]
      have : |3 * s + 2 * s ^ 2| ≤ 5 * |s| := by
        calc |3 * s + 2 * s ^ 2| ≤ |3 * s| + |2 * s ^ 2| := abs_add_le _ _
          _ = 3 * |s| + 2 * |s| * |s| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
                abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sq, abs_mul, mul_assoc]
          _ ≤ 3 * |s| + 2 * |s| * 1 := by gcongr
          _ = 5 * |s| := by ring
      linarith
  · have h1' : 1 < t := lt_of_le_of_ne (not_lt.1 hlt1) (Ne.symm h1)
    have h2' : t < 2 := lt_of_le_of_ne (not_lt.1 hgt2) h2
    have hdv : cut1DDeriv t = -6 * (t - 1) + 6 * (t - 1) ^ 2 := by
      unfold cut1DDeriv
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    rw [hdv]
    refine (hp t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1' h2'] with x hx
    unfold cut1D
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2])]

theorem continuous_cut1DDeriv : Continuous cut1DDeriv := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases h1 : t < 1
  · exact continuousAt_const.congr (by
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact (cut1DDeriv_eq_zero_of_lt_one hx).symm)
  by_cases h2 : 2 < t
  · exact continuousAt_const.congr (by
      filter_upwards [Ioi_mem_nhds h2] with x hx
      exact (cut1DDeriv_eq_zero_of_two_lt hx).symm)
  by_cases ht1 : t = 1
  · subst ht1
    rw [ContinuousAt, show cut1DDeriv 1 = 0 by simp [cut1DDeriv]]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (lt_min zero_lt_one (by positivity : 0 < ε / 12))] with x hx
    rw [mem_ball, Real.dist_eq] at hx
    rw [dist_zero_right, Real.norm_eq_abs]
    have hx1 : |x - 1| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hxε : |x - 1| < ε / 12 := lt_of_lt_of_le hx (min_le_right _ _)
    unfold cut1DDeriv
    split_ifs
    · simpa using hε
    · simpa using hε
    · calc |-6 * (x - 1) + 6 * (x - 1) ^ 2|
          ≤ |-6 * (x - 1)| + |6 * (x - 1) ^ 2| := abs_add_le _ _
        _ = 6 * |x - 1| + 6 * |x - 1| * |x - 1| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
              abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), sq, abs_mul, mul_assoc]
        _ ≤ 6 * |x - 1| + 6 * |x - 1| * 1 := by gcongr
        _ = 12 * |x - 1| := by ring
        _ < ε := by linarith
  by_cases ht2 : t = 2
  · subst ht2
    rw [ContinuousAt, show cut1DDeriv 2 = 0 by simp [cut1DDeriv]]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (2 : ℝ) (lt_min zero_lt_one (by positivity : 0 < ε / 12))] with x hx
    rw [mem_ball, Real.dist_eq] at hx
    rw [dist_zero_right, Real.norm_eq_abs]
    have hx1 : |x - 2| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hxε : |x - 2| < ε / 12 := lt_of_lt_of_le hx (min_le_right _ _)
    unfold cut1DDeriv
    split_ifs
    · simpa using hε
    · simpa using hε
    · have e : -6 * (x - 1) + 6 * (x - 1) ^ 2 = 6 * (x - 2) + 6 * (x - 2) ^ 2 := by ring
      rw [e]
      calc |6 * (x - 2) + 6 * (x - 2) ^ 2|
          ≤ |6 * (x - 2)| + |6 * (x - 2) ^ 2| := abs_add_le _ _
        _ = 6 * |x - 2| + 6 * |x - 2| * |x - 2| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
              abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), sq, abs_mul, mul_assoc]
        _ ≤ 6 * |x - 2| + 6 * |x - 2| * 1 := by gcongr
        _ = 12 * |x - 2| := by ring
        _ < ε := by linarith
  · have h1' : 1 < t := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ht1)
    have h2' : t < 2 := lt_of_le_of_ne (not_lt.1 h2) ht2
    refine (by fun_prop : ContinuousAt (fun x : ℝ => -6 * (x - 1) + 6 * (x - 1) ^ 2) t).congr ?_
    filter_upwards [Ioo_mem_nhds h1' h2'] with x hx
    unfold cut1DDeriv
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2])]

/-- Compactly supported `C¹` radial cutoff equal to `1` on `‖w‖ ≤ R` and `0` on `‖w‖ ≥ 2 R`. -/
def radialCutoff (R : ℝ) (w : V3) : ℝ := cut1D (‖w‖ / R)

theorem radialCutoff_nonneg (R : ℝ) (w : V3) : 0 ≤ radialCutoff R w := cut1D_nonneg _

theorem radialCutoff_le_one (R : ℝ) (w : V3) : radialCutoff R w ≤ 1 := cut1D_le_one _

theorem radialCutoff_eq_one {R : ℝ} (hR : 0 < R) {w : V3} (hw : ‖w‖ ≤ R) :
    radialCutoff R w = 1 :=
  cut1D_of_le_one ((div_le_one hR).2 hw)

theorem radialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {w : V3} (hw : 2 * R ≤ ‖w‖) :
    radialCutoff R w = 0 :=
  cut1D_of_two_le ((le_div_iff₀ hR).2 hw)

theorem tendsto_radialCutoff (w : V3) :
    Tendsto (fun n : ℕ => radialCutoff ((n : ℝ) + 1) w) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖w‖] with n hn
  exact (radialCutoff_eq_one (by positivity) (by linarith)).symm

theorem hasFDerivAt_radialCutoff {R : ℝ} (hR : 0 < R) (w : V3) :
    HasFDerivAt (radialCutoff R)
      ((if w = 0 then (0 : ℝ) else cut1DDeriv (‖w‖ / R) / (R * ‖w‖)) • innerSL ℝ w) w := by
  by_cases hw : ‖w‖ < R
  · have hzero : (if w = 0 then (0 : ℝ) else cut1DDeriv (‖w‖ / R) / (R * ‖w‖)) = 0 := by
      split_ifs with hw0
      · rfl
      · rw [cut1DDeriv_eq_zero_of_lt_one ((div_lt_one hR).2 hw), zero_div]
    rw [hzero, zero_smul]
    refine (hasFDerivAt_const (1 : ℝ) w).congr_of_eventuallyEq ?_
    filter_upwards [(Metric.isOpen_ball (x := (0 : V3)) (ε := R)).mem_nhds
      (mem_ball_zero_iff.2 hw)] with z hz
    exact radialCutoff_eq_one hR (mem_ball_zero_iff.1 hz).le
  · push Not at hw
    have hw0 : w ≠ 0 := by
      intro h; subst h; simp at hw; linarith
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 : HasFDerivAt (fun z : V3 => ‖z‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
      have hsq := hasFDerivAt_norm_sq w
      have hs := (Real.hasDerivAt_sqrt (by positivity : ‖w‖ ^ 2 ≠ 0)).comp_hasFDerivAt w hsq
      have hfun : ((fun x : ℝ => Real.sqrt x) ∘ fun z : V3 => ‖z‖ ^ 2) = fun z : V3 => ‖z‖ := by
        ext z; exact Real.sqrt_sq (norm_nonneg z)
      rw [hfun, Real.sqrt_sq hwn.le] at hs
      refine hs.congr_fderiv ?_
      ext x
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp
    have h2 : HasFDerivAt (fun z : V3 => ‖z‖ / R) ((R * ‖w‖)⁻¹ • innerSL ℝ w) w := by
      have hm := h1.mul_const R⁻¹
      have hfun : (fun z : V3 => ‖z‖ * R⁻¹) = fun z : V3 => ‖z‖ / R := by
        ext z; rw [div_eq_mul_inv]
      rw [hfun] at hm
      refine hm.congr_fderiv ?_
      ext x
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have h3 := (hasDerivAt_cut1D (‖w‖ / R)).comp_hasFDerivAt w h2
    rw [ite_eq_right hw0]
    refine h3.congr_fderiv ?_
    ext x
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring

theorem isC1TestOn_radialCutoff {R : ℝ} (hR : 0 < R) :
    TruthMines.Core.Analysis.IsC1TestOn univ (radialCutoff R) := by
  refine ⟨?_, ?_, subset_univ _⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun w => (hasFDerivAt_radialCutoff hR w).differentiableAt, ?_⟩
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : ‖w‖ < R
    · refine (continuousAt_const (y := (0 : V3 →L[ℝ] ℝ))).congr ?_
      filter_upwards [(Metric.isOpen_ball (x := (0 : V3)) (ε := R)).mem_nhds
        (mem_ball_zero_iff.2 hw)] with z hz
      have hzn : ‖z‖ < R := mem_ball_zero_iff.1 hz
      rw [(hasFDerivAt_radialCutoff hR z).fderiv]
      split_ifs with hz0
      · simp
      · rw [cut1DDeriv_eq_zero_of_lt_one ((div_lt_one hR).2 hzn), zero_div, zero_smul]
    · push Not at hw
      have hw0 : w ≠ 0 := fun h => by subst h; simp at hw; linarith
      have hcont : ContinuousAt
          (fun z : V3 => (cut1DDeriv (‖z‖ / R) / (R * ‖z‖)) • innerSL ℝ z) w := by
        have h1 : ContinuousAt (fun z : V3 => cut1DDeriv (‖z‖ / R)) w :=
          (continuous_cut1DDeriv.comp (continuous_norm.div_const R)).continuousAt
        have h2 : ContinuousAt (fun z : V3 => R * ‖z‖) w :=
          (continuous_const.mul continuous_norm).continuousAt
        have h3 : ContinuousAt (fun z : V3 => innerSL ℝ z) w :=
          (innerSL ℝ (E := V3)).continuous.continuousAt
        exact (h1.div h2 (by positivity)).smul h3
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
      rw [(hasFDerivAt_radialCutoff hR z).fderiv, ite_eq_right hz]
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V3) (2 * R))
      fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    push Not at h
    exact hw (radialCutoff_eq_zero hR h.le)

theorem abs_partial_radialCutoff_le {R : ℝ} (hR : 0 < R) (j : Fin 3) (w : V3) :
    |fderiv ℝ (radialCutoff R) w (EuclideanSpace.single j 1)| ≤ 2 / R := by
  rw [(hasFDerivAt_radialCutoff hR w).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  split_ifs with hw0
  · simp; positivity
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hwj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hR hwn)]
    calc |cut1DDeriv (‖w‖ / R)| / (R * ‖w‖) * |w j|
        ≤ 2 / (R * ‖w‖) * ‖w‖ := by
          gcongr
          exact abs_cut1DDeriv_le _
      _ = 2 / R := by field_simp

theorem partial_radialCutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R) (j : Fin 3) {w : V3}
    (hw : ‖w‖ < R) :
    fderiv ℝ (radialCutoff R) w (EuclideanSpace.single j 1) = 0 := by
  rw [(hasFDerivAt_radialCutoff hR w).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  split_ifs with hw0
  · simp
  · rw [cut1DDeriv_eq_zero_of_lt_one ((div_lt_one hR).2 hw), zero_div, zero_mul]

/-- Integration by parts on `V3` against a compactly supported `C¹` radial cutoff. -/
theorem integral_mul_partial_radialCutoff {g : V3 → ℝ} (hg : ContDiff ℝ 1 g)
    {R : ℝ} (hR : 0 < R) (j : Fin 3) :
    ∫ w : V3, g w * fderiv ℝ (radialCutoff R) w (EuclideanSpace.single j 1) =
      -∫ w : V3, fderiv ℝ g w (EuclideanSpace.single j 1) * radialCutoff R w :=
  (isC1TestOn_radialCutoff hR).integral_mul_fderiv hg (EuclideanSpace.single j 1)

/-- Integration by parts on `V3` for `C¹` functions with integrable factors (via radial cutoff). -/
theorem integral_mul_partial_eq_neg {φ f : V3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hf : ContDiff ℝ 1 f)
    (j : Fin 3)
    (hprod : Integrable fun w : V3 => φ w * f w)
    (h1 : Integrable fun w : V3 => φ w * fderiv ℝ f w (EuclideanSpace.single j 1))
    (h2 : Integrable fun w : V3 => fderiv ℝ φ w (EuclideanSpace.single j 1) * f w) :
    ∫ w : V3, φ w * fderiv ℝ f w (EuclideanSpace.single j 1) =
      -∫ w : V3, fderiv ℝ φ w (EuclideanSpace.single j 1) * f w := by
  let e : V3 := EuclideanSpace.single j 1
  have hstep : ∀ n : ℕ,
      ∫ w : V3, φ w * fderiv ℝ f w e * radialCutoff ((n : ℝ) + 1) w =
        -∫ w : V3, (fderiv ℝ φ w e * f w * radialCutoff ((n : ℝ) + 1) w +
          φ w * f w * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w e) := by
    intro n
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := integral_mul_partial_radialCutoff (hφ.mul hf) hR j
    have hfderiv : ∀ w : V3, fderiv ℝ (fun z => φ z * f z) w e =
        fderiv ℝ φ w e * f w + φ w * fderiv ℝ f w e := fun w => by
      have hd := ((hφ.differentiable one_ne_zero w).hasFDerivAt.mul
        (hf.differentiable one_ne_zero w).hasFDerivAt).fderiv
      change fderiv ℝ (φ * f) w e = _
      rw [hd]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    change ∫ w : V3, φ w * f w * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w e =
      -∫ w : V3, fderiv ℝ (fun z => φ z * f z) w e * radialCutoff ((n : ℝ) + 1) w at h
    simp_rw [hfderiv, add_mul] at h
    have hiA : Integrable fun w : V3 => fderiv ℝ φ w e * f w * radialCutoff ((n : ℝ) + 1) w :=
      h2.mul_bdd (by exact (isC1TestOn_radialCutoff hR).1.continuous.aestronglyMeasurable)
        (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    have hiB : Integrable fun w : V3 => φ w * fderiv ℝ f w e * radialCutoff ((n : ℝ) + 1) w :=
      h1.mul_bdd (by exact (isC1TestOn_radialCutoff hR).1.continuous.aestronglyMeasurable)
        (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    rw [integral_add hiA hiB] at h
    have hiC : Integrable fun w : V3 =>
        φ w * f w * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w e :=
      hprod.mul_bdd ((isC1TestOn_radialCutoff hR).continuous_fderiv_apply e).aestronglyMeasurable
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs]; exact abs_partial_radialCutoff_le hR j w)
    rw [integral_add hiA hiC]
    linarith
  have ht1 : Tendsto
      (fun n : ℕ => ∫ w : V3, φ w * fderiv ℝ f w e * radialCutoff ((n : ℝ) + 1) w)
      atTop (nhds (∫ w : V3, φ w * fderiv ℝ f w e)) := by
    have hRpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine tendsto_integral_of_dominated_convergence (fun w => ‖φ w * fderiv ℝ f w e‖)
      (fun n => (h1.aestronglyMeasurable.mul
        (isC1TestOn_radialCutoff (hRpos n)).1.continuous.aestronglyMeasurable))
      h1.norm (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (radialCutoff_nonneg _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (radialCutoff_le_one _ _)
    · simpa using (tendsto_radialCutoff w).const_mul (φ w * fderiv ℝ f w e)
  have ht2 : Tendsto
      (fun n : ℕ => ∫ w : V3, (fderiv ℝ φ w e * f w * radialCutoff ((n : ℝ) + 1) w +
        φ w * f w * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w e))
      atTop (nhds (∫ w : V3, fderiv ℝ φ w e * f w)) := by
    have hRpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine tendsto_integral_of_dominated_convergence
      (fun w => ‖fderiv ℝ φ w e * f w‖ + 2 * ‖φ w * f w‖)
      (fun n => (h2.aestronglyMeasurable.mul
          (isC1TestOn_radialCutoff (hRpos n)).1.continuous.aestronglyMeasurable).add
        (hprod.aestronglyMeasurable.mul
          ((isC1TestOn_radialCutoff (hRpos n)).continuous_fderiv_apply e).aestronglyMeasurable))
      (h2.norm.add (hprod.norm.const_mul 2))
      (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (radialCutoff_nonneg _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (radialCutoff_le_one _ _)
      · rw [norm_mul, Real.norm_eq_abs, mul_comm (2 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (φ w * f w))
        exact (abs_partial_radialCutoff_le (hRpos n) j w).trans
          (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · have ha : Tendsto (fun n : ℕ => fderiv ℝ φ w e * f w * radialCutoff ((n : ℝ) + 1) w)
          atTop (nhds (fderiv ℝ φ w e * f w)) := by
        simpa using (tendsto_radialCutoff w).const_mul (fderiv ℝ φ w e * f w)
      have hb : Tendsto
          (fun n : ℕ => φ w * f w * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w e)
          atTop (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖w‖] with n hn
        rw [partial_radialCutoff_eq_zero_of_lt (hRpos n) j (by linarith), mul_zero]
      simpa using ha.add hb
  have ht2' := ht2.neg
  have hcongr : (fun n : ℕ => ∫ w : V3, φ w * fderiv ℝ f w e * radialCutoff ((n : ℝ) + 1) w) =
      fun n : ℕ => -∫ w : V3, (fderiv ℝ φ w e * f w * radialCutoff ((n : ℝ) + 1) w +
        φ w * f w * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w e) := funext hstep
  rw [hcongr] at ht1
  exact tendsto_nhds_unique ht1 ht2'

theorem partial_eq_gradient_coord {f : V3 → ℝ} (hf : Differentiable ℝ f) (j : Fin 3) (w : V3) :
    fderiv ℝ f w (EuclideanSpace.single j 1) = gradient f w j := by
  have h := congrArg (fun L : V3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
    (hf w).hasGradientAt.hasFDerivAt.fderiv
  rw [h, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-! ### Elementary entropy bound and uniform non-concentration -/

/-- Elementary pointwise entropy lower bound: `x log x + x ‖v‖² ≥ x - exp(-‖v‖²)` for all `x ≥ 0`
and `v ∈ ℝ³`. -/
theorem mul_log_add_mul_norm_sq_ge {x : ℝ} (hx : 0 ≤ x) (v : V3) :
    x - Real.exp (-‖v‖ ^ 2) ≤ x * Real.log x + x * ‖v‖ ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.exp_nonneg]
  · have h := Real.log_le_sub_one_of_pos (show 0 < (x * Real.exp (‖v‖ ^ 2))⁻¹ by positivity)
    rw [Real.log_inv, Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub, mul_one, mul_inv_rev, mul_comm (Real.exp (‖v‖ ^ 2))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul, ← Real.exp_neg] at hmul
    linarith

/-- Uniform upper bound on `∫_{f > 1} f log f` from energy `≤ E₀` and entropy `≤ H₀`. -/
def entropyPosBound (E₀ H₀ : ℝ) : ℝ :=
  max 0 (H₀ + E₀ + ∫ v : V3, Real.exp (-‖v‖ ^ 2))

theorem entropyPosBound_nonneg (E₀ H₀ : ℝ) : 0 ≤ entropyPosBound E₀ H₀ :=
  le_max_left _ _

theorem integrable_exp_neg_norm_sq : Integrable (fun v : V3 => Real.exp (-‖v‖ ^ 2)) := by
  simpa using integrable_exp_neg_mul_norm_sub_sq (E := V3) one_pos 0

theorem lintegral_pos_entropy_le {f : V3 → ℝ} (hf0 : ∀ v, 0 ≤ f v)
    (hf : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hH : Integrable fun v : V3 => f v * Real.log (f v))
    {E₀ H₀ : ℝ} (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀) :
    ∫⁻ v in {v : V3 | 1 < f v}, ENNReal.ofReal (f v * Real.log (f v)) ≤
      ENNReal.ofReal (entropyPosBound E₀ H₀) := by
  let fmk := hf.aestronglyMeasurable.aemeasurable.mk f
  let A : Set V3 := {v : V3 | 1 < fmk v}
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const hf.aestronglyMeasurable.aemeasurable.measurable_mk
  have hA_ae : {v : V3 | 1 < f v} =ᵐ[volume] A := by
    filter_upwards [hf.aestronglyMeasurable.aemeasurable.ae_eq_mk] with v hv
    exact propext (by simp [A, fmk, hv])
  let g : V3 → ℝ := fun v => f v * Real.log (f v) + ‖v‖ ^ 2 * f v + Real.exp (-‖v‖ ^ 2)
  have hg_nn : ∀ v : V3, 0 ≤ g v := fun v => by
    have := mul_log_add_mul_norm_sq_ge (hf0 v) v
    simp only [g]
    linarith [hf0 v]
  have hg_int : Integrable g := (hH.add hE).add integrable_exp_neg_norm_sq
  have h1 : ∫⁻ v in {v : V3 | 1 < f v}, ENNReal.ofReal (f v * Real.log (f v)) ≤
      ∫⁻ v, ENNReal.ofReal (g v) := by
    calc ∫⁻ v in {v : V3 | 1 < f v}, ENNReal.ofReal (f v * Real.log (f v))
        = ∫⁻ v in A, ENNReal.ofReal (f v * Real.log (f v)) := setLIntegral_congr hA_ae
      _ = ∫⁻ v, A.indicator (fun w => ENNReal.ofReal (f w * Real.log (f w))) v :=
          (lintegral_indicator hAm _).symm
      _ ≤ ∫⁻ v, ENNReal.ofReal (g v) := by
          refine lintegral_mono_ae (ae_of_all _ fun v => ?_)
          by_cases hmem : v ∈ A
          · rw [indicator_of_mem hmem]
            apply ENNReal.ofReal_le_ofReal
            simp only [g]
            have : 0 ≤ ‖v‖ ^ 2 * f v := mul_nonneg (sq_nonneg _) (hf0 v)
            linarith [Real.exp_nonneg (-‖v‖ ^ 2)]
          · rw [indicator_of_notMem hmem]; exact zero_le
  have h2 : ∫⁻ v, ENNReal.ofReal (g v) = ENNReal.ofReal (∫ v, g v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  have h3 : ∫ v, g v ≤ entropyPosBound E₀ H₀ := by
    have : ∫ v, g v = entropy f + energy f + ∫ v : V3, Real.exp (-‖v‖ ^ 2) := by
      simp only [g, entropy, energy]
      rw [integral_add (f := fun v : V3 => f v * Real.log (f v) + ‖v‖ ^ 2 * f v)
          (hH.add hE) integrable_exp_neg_norm_sq, integral_add hH hE]
    rw [this, entropyPosBound]
    exact (by linarith : _ ≤ H₀ + E₀ + ∫ v : V3, Real.exp (-‖v‖ ^ 2)).trans (le_max_right _ _)
  exact h1.trans (h2 ▸ ENNReal.ofReal_le_ofReal h3)

/-- Explicit radius parameter for uniform non-concentration. -/
def nonconcRadius (E₀ ε : ℝ) : ℝ := max 1 (Real.sqrt (3 * E₀ / ε))

/-- Explicit truncation level for uniform non-concentration. -/
def nonconcLevel (E₀ H₀ ε : ℝ) : ℝ := Real.exp (3 * entropyPosBound E₀ H₀ / ε + 1)

/-- Explicit measure threshold for uniform non-concentration. -/
def nonconcDelta (E₀ H₀ ε : ℝ) : ℝ := ε / (3 * nonconcLevel E₀ H₀ ε)

theorem one_le_nonconcRadius (E₀ ε : ℝ) : 1 ≤ nonconcRadius E₀ ε := le_max_left _ _

theorem one_lt_nonconcLevel (E₀ H₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 < nonconcLevel E₀ H₀ ε := by
  unfold nonconcLevel
  rw [Real.one_lt_exp_iff]
  have := entropyPosBound_nonneg E₀ H₀
  positivity

theorem nonconcDelta_pos (E₀ H₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < nonconcDelta E₀ H₀ ε := by
  unfold nonconcDelta
  have := one_lt_nonconcLevel E₀ H₀ hε
  positivity

/-- Uniform non-concentration lemma: for any nonnegative density with `mass f ≥ M₀`,
`energy f ≤ E₀`, `entropy f ≤ H₀`, and any measurable `S` with `volume S ≤ nonconcDelta E₀ H₀ ε`,
at least `M₀ - ε` of the mass lies in `ball 0 (nonconcRadius E₀ ε) \ S`. -/
theorem nonconcentration_ball_diff_lintegral {f : V3 → ℝ} (hf0 : ∀ v, 0 ≤ f v)
    (hf : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hH : Integrable fun v : V3 => f v * Real.log (f v))
    {M₀ E₀ H₀ ε : ℝ} (hE₀ : 0 ≤ E₀) (hε : 0 < ε)
    (hM_le : M₀ ≤ mass f) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    {S : Set V3} (hSm : MeasurableSet S)
    (hSvol : volume S ≤ ENNReal.ofReal (nonconcDelta E₀ H₀ ε)) :
    ENNReal.ofReal (M₀ - ε) ≤
      ∫⁻ v in ball (0 : V3) (nonconcRadius E₀ ε) \ S, ENNReal.ofReal (f v) := by
  set R := nonconcRadius E₀ ε
  set K := nonconcLevel E₀ H₀ ε
  set η := nonconcDelta E₀ H₀ ε
  have hR1 : 1 ≤ R := one_le_nonconcRadius E₀ ε
  have hK1 : 1 < K := one_lt_nonconcLevel E₀ H₀ hε
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK1
  have hlogK_val : Real.log K = 3 * entropyPosBound E₀ H₀ / ε + 1 := Real.log_exp _
  have hHpos := lintegral_pos_entropy_le hf0 hf hE hH hE_le hH_le
  -- Tail bound: ∫_{B_R^c} f ≤ ε / 3
  have htail : ∫⁻ v in (ball (0 : V3) R)ᶜ, ENNReal.ofReal (f v) ≤ ENNReal.ofReal (ε / 3) := by
    have hRsq : 3 * E₀ / ε ≤ R ^ 2 := by
      calc 3 * E₀ / ε = Real.sqrt (3 * E₀ / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hpt : ∀ v ∈ (ball (0 : V3) R)ᶜ,
        ENNReal.ofReal (f v) ≤ ENNReal.ofReal (R ^ 2)⁻¹ * ENNReal.ofReal (‖v‖ ^ 2 * f v) := by
      intro v hv
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hv
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hvsq : R ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by linarith) hv 2
      have h1 : 1 ≤ (R ^ 2)⁻¹ * ‖v‖ ^ 2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hvsq
      calc f v = 1 * f v := (one_mul _).symm
        _ ≤ (R ^ 2)⁻¹ * ‖v‖ ^ 2 * f v := mul_le_mul_of_nonneg_right h1 (hf0 v)
        _ = (R ^ 2)⁻¹ * (‖v‖ ^ 2 * f v) := by ring
    calc ∫⁻ v in (ball (0 : V3) R)ᶜ, ENNReal.ofReal (f v)
        ≤ ∫⁻ v in (ball (0 : V3) R)ᶜ,
            ENNReal.ofReal (R ^ 2)⁻¹ * ENNReal.ofReal (‖v‖ ^ 2 * f v) :=
          setLIntegral_mono' measurableSet_ball.compl hpt
      _ = ENNReal.ofReal (R ^ 2)⁻¹ * ∫⁻ v in (ball (0 : V3) R)ᶜ,
            ENNReal.ofReal (‖v‖ ^ 2 * f v) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (R ^ 2)⁻¹ * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2 * f v) :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal ((R ^ 2)⁻¹ * energy f) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hE
              (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (hf0 v)),
            ← ENNReal.ofReal_mul (by positivity)]
          rfl
      _ ≤ ENNReal.ofReal (ε / 3) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (R ^ 2)⁻¹ * energy f ≤ (R ^ 2)⁻¹ * E₀ := by gcongr
          have h2 : (R ^ 2)⁻¹ * E₀ ≤ ε / 3 := by
            rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
            have := (div_le_iff₀ hε).1 hRsq
            linarith
          exact h1.trans h2
  -- High-value bound: ∫_{f > K} f ≤ ε / 3
  have hhigh : ∫⁻ v in {v : V3 | K < f v}, ENNReal.ofReal (f v) ≤ ENNReal.ofReal (ε / 3) := by
    have hpt : ∀ v ∈ {v : V3 | K < f v},
        ENNReal.ofReal (f v) ≤ ENNReal.ofReal (Real.log K)⁻¹ *
          ENNReal.ofReal (f v * Real.log (f v)) := by
      intro v hv
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log K ≤ Real.log (f v) := Real.log_le_log (by linarith) hv.le
      have h1 : 1 ≤ (Real.log K)⁻¹ * Real.log (f v) := by
        rw [inv_mul_eq_div, one_le_div hlogK_pos]; exact hlog
      calc f v = f v * 1 := (mul_one _).symm
        _ ≤ f v * ((Real.log K)⁻¹ * Real.log (f v)) := mul_le_mul_of_nonneg_left h1 (hf0 v)
        _ = (Real.log K)⁻¹ * (f v * Real.log (f v)) := by ring
    let fmk := hf.aestronglyMeasurable.aemeasurable.mk f
    have hfmk_m : MeasurableSet {v : V3 | K < fmk v} :=
      measurableSet_lt measurable_const hf.aestronglyMeasurable.aemeasurable.measurable_mk
    have hsub : {v : V3 | K < f v} ⊆ {v : V3 | 1 < f v} := fun v hv => hK1.trans hv
    have hae_K : {v : V3 | K < f v} =ᵐ[volume] {v : V3 | K < fmk v} := by
      filter_upwards [hf.aestronglyMeasurable.aemeasurable.ae_eq_mk] with v hv
      exact propext (by simp [fmk, hv])
    calc ∫⁻ v in {v : V3 | K < f v}, ENNReal.ofReal (f v)
        = ∫⁻ v in {v : V3 | K < fmk v}, ENNReal.ofReal (f v) := setLIntegral_congr hae_K
      _ ≤ ∫⁻ v in {v : V3 | K < fmk v},
            ENNReal.ofReal (Real.log K)⁻¹ * ENNReal.ofReal (f v * Real.log (f v)) := by
          refine lintegral_mono_ae ((ae_restrict_iff' hfmk_m).2 ?_)
          filter_upwards [hf.aestronglyMeasurable.aemeasurable.ae_eq_mk] with v hv hmem
          exact hpt v (by simpa [fmk, hv] using hmem)
      _ = ENNReal.ofReal (Real.log K)⁻¹ *
            ∫⁻ v in {v : V3 | K < fmk v}, ENNReal.ofReal (f v * Real.log (f v)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.log K)⁻¹ *
            ∫⁻ v in {v : V3 | K < f v}, ENNReal.ofReal (f v * Real.log (f v)) := by
          rw [setLIntegral_congr hae_K.symm]
      _ ≤ ENNReal.ofReal (Real.log K)⁻¹ *
            ∫⁻ v in {v : V3 | 1 < f v}, ENNReal.ofReal (f v * Real.log (f v)) :=
          mul_le_mul' le_rfl (lintegral_mono_set hsub)
      _ ≤ ENNReal.ofReal (Real.log K)⁻¹ * ENNReal.ofReal (entropyPosBound E₀ H₀) := by gcongr
      _ = ENNReal.ofReal (entropyPosBound E₀ H₀ / Real.log K) := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
      _ ≤ ENNReal.ofReal (ε / 3) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_div_iff₀ hlogK_pos (by norm_num : (0 : ℝ) < 3), hlogK_val]
          have : 3 * entropyPosBound E₀ H₀ / ε * ε = 3 * entropyPosBound E₀ H₀ := by field_simp
          nlinarith [entropyPosBound_nonneg E₀ H₀]
  -- Small-set truncated bound: ∫_{S ∩ {f ≤ K}} f ≤ ε / 3
  have hsmall : ∫⁻ v in S ∩ {v : V3 | f v ≤ K}, ENNReal.ofReal (f v) ≤ ENNReal.ofReal (ε / 3) := by
    let fmk := hf.aestronglyMeasurable.aemeasurable.mk f
    have hsm_m : MeasurableSet (S ∩ {v : V3 | fmk v ≤ K}) :=
      hSm.inter (measurableSet_le hf.aestronglyMeasurable.aemeasurable.measurable_mk measurable_const)
    have hae_s : (S ∩ {v : V3 | f v ≤ K}) =ᵐ[volume] (S ∩ {v : V3 | fmk v ≤ K}) := by
      filter_upwards [hf.aestronglyMeasurable.aemeasurable.ae_eq_mk] with v hv
      exact propext (by simp [fmk, hv])
    calc ∫⁻ v in S ∩ {v : V3 | f v ≤ K}, ENNReal.ofReal (f v)
        = ∫⁻ v in S ∩ {v : V3 | fmk v ≤ K}, ENNReal.ofReal (f v) := setLIntegral_congr hae_s
      _ ≤ ∫⁻ _ in S ∩ {v : V3 | fmk v ≤ K}, ENNReal.ofReal K := by
          refine lintegral_mono_ae ((ae_restrict_iff' hsm_m).2 ?_)
          filter_upwards [hf.aestronglyMeasurable.aemeasurable.ae_eq_mk] with v hv hmem
          exact ENNReal.ofReal_le_ofReal (by simpa [fmk, hv] using hmem.2)
      _ = ENNReal.ofReal K * volume (S ∩ {v : V3 | fmk v ≤ K}) := by simp
      _ ≤ ENNReal.ofReal K * volume S := by gcongr; exact inter_subset_left
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal (K * η) := (ENNReal.ofReal_mul (by linarith)).symm
      _ = ENNReal.ofReal (ε / 3) := by
          congr 1
          change K * (ε / (3 * K)) = ε / 3
          have hKne : K ≠ 0 := by linarith
          field_simp
  -- Combine all three exclusions
  have hcover : (univ : Set V3) ⊆ (ball (0 : V3) R \ S) ∪ (ball (0 : V3) R)ᶜ ∪
      {v : V3 | K < f v} ∪ (S ∩ {v : V3 | f v ≤ K}) := by
    intro v _
    by_cases h1 : v ∈ ball (0 : V3) R
    · by_cases h2 : v ∈ S
      · by_cases h3 : f v ≤ K
        · exact Or.inr ⟨h2, h3⟩
        · exact Or.inl (Or.inr (not_le.1 h3))
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inr h1))
  have htot : ENNReal.ofReal M₀ ≤
      (∫⁻ v in ball (0 : V3) R \ S, ENNReal.ofReal (f v)) +
        ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
    calc ENNReal.ofReal M₀
        ≤ ENNReal.ofReal (mass f) := ENNReal.ofReal_le_ofReal hM_le
      _ = ∫⁻ v, ENNReal.ofReal (f v) :=
          ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0)
      _ = ∫⁻ v in univ, ENNReal.ofReal (f v) := by simp
      _ ≤ (∫⁻ v in ball (0 : V3) R \ S, ENNReal.ofReal (f v)) +
            (∫⁻ v in (ball (0 : V3) R)ᶜ, ENNReal.ofReal (f v)) +
            (∫⁻ v in {v : V3 | K < f v}, ENNReal.ofReal (f v)) +
            (∫⁻ v in S ∩ {v : V3 | f v ≤ K}, ENNReal.ofReal (f v)) :=
          (lintegral_mono_set hcover).trans
            (((lintegral_union_le _ _ _).trans (add_le_add
              ((lintegral_union_le _ _ _).trans (add_le_add
                (lintegral_union_le _ _ _) le_rfl)) le_rfl)))
      _ ≤ _ := by gcongr
  have hsum_eps : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hrearr : ∀ a b c d : ℝ≥0∞, a + b + c + d = a + (b + c + d) := fun a b c d => by ring
  rw [hrearr, hsum_eps] at htot
  by_cases hMε : M₀ - ε ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hMε]; exact zero_le
  · push Not at hMε
    have hsplit : ENNReal.ofReal M₀ = ENNReal.ofReal (M₀ - ε) + ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hMε.le hε.le, sub_add_cancel]
    rw [hsplit] at htot
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 htot

/-! ### Box, cylinder, and slab Lebesgue measure bounds in `ℝ³` -/

/-- Explicit cross product in `V3`, used to complete an orthonormal pair to an orthonormal basis. -/
def cross3 (a b : V3) : V3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Extend any unit vector `e0 ∈ V3` to a linear isometry equivalence sending `e_0` to `e0`. -/
theorem exists_orthonormal_triple {e0 : V3} (he0 : ‖e0‖ = 1) :
    ∃ (e1 e2 : V3), ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ⟪e0, e1⟫ = 0 ∧ ⟪e0, e2⟫ = 0 ∧ ⟪e1, e2⟫ = 0 := by
  obtain ⟨e1, he1, h01⟩ := exists_unit_inner_eq_zero (by simp) e0
  let e2 : V3 := cross3 e0 e1
  have hn2 : ‖e2‖ ^ 2 = 1 := by
    have h := norm_sq_mul_sub_inner_sq_eq_sum_lt e0 e1
    rw [he0, he1, h01] at h
    have heq : ‖e2‖ ^ 2 = crossComp e0 e1 0 1 ^ 2 + crossComp e0 e1 0 2 ^ 2 +
        crossComp e0 e1 1 2 ^ 2 := by
      simp only [e2, cross3, crossComp, norm_sq_eq_sum, Fin.sum_univ_three]
      change (e0 1 * e1 2 - e0 2 * e1 1) ^ 2 + (e0 2 * e1 0 - e0 0 * e1 2) ^ 2 +
        (e0 0 * e1 1 - e0 1 * e1 0) ^ 2 = _
      ring
    linarith
  have he2 : ‖e2‖ = 1 := by
    have : ‖e2‖ = Real.sqrt (‖e2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg e2)).symm
    rw [this, hn2, Real.sqrt_one]
  have h02 : ⟪e0, e2⟫ = 0 := by
    simp only [e2, cross3, inner_eq_sum, Fin.sum_univ_three]
    change e0 0 * (e0 1 * e1 2 - e0 2 * e1 1) + e0 1 * (e0 2 * e1 0 - e0 0 * e1 2) +
      e0 2 * (e0 0 * e1 1 - e0 1 * e1 0) = 0
    ring
  have h12 : ⟪e1, e2⟫ = 0 := by
    simp only [e2, cross3, inner_eq_sum, Fin.sum_univ_three]
    change e1 0 * (e0 1 * e1 2 - e0 2 * e1 1) + e1 1 * (e0 2 * e1 0 - e0 0 * e1 2) +
      e1 2 * (e0 0 * e1 1 - e0 1 * e1 0) = 0
    ring
  exact ⟨e1, e2, he1, he2, h01, h02, h12⟩

/-- Coordinate map associated with an orthonormal triple `(e0, e1, e2)` in `V3`. -/
def tripleIsometry (e0 e1 e2 : V3)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : ⟪e0, e1⟫ = 0) (h02 : ⟪e0, e2⟫ = 0) (h12 : ⟪e1, e2⟫ = 0) : V3 ≃ₗᵢ[ℝ] V3 :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun x => WithLp.toLp 2 ![⟪x, e0⟫, ⟪x, e1⟫, ⟪x, e2⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_left]
      norm_map' := fun x => by
        have hon : Orthonormal ℝ ![e0, e1, e2] := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [h0, h1, h2, h01, h02, h12,
              real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2]
        have hsq : ‖(WithLp.toLp 2 ![⟪x, e0⟫, ⟪x, e1⟫, ⟪x, e2⟫] : V3)‖ ^ 2 = ‖x‖ ^ 2 := by
          have hbot : (Submodule.span ℝ (Set.range ![e0, e1, e2]))ᗮ = ⊥ := by
            have := Submodule.finrank_add_finrank_orthogonal
              (Submodule.span ℝ (Set.range ![e0, e1, e2]))
            have hfr : finrank ℝ (Submodule.span ℝ (Set.range ![e0, e1, e2])) = 3 := by
              rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
            rw [hfr, finrank_euclideanSpace_fin] at this
            exact Submodule.finrank_eq_zero.1 (by omega)
          let b : OrthonormalBasis (Fin 3) ℝ V3 := OrthonormalBasis.mkOfOrthogonalEqBot hon hbot
          have hp := b.sum_sq_inner_right x
          rw [Fin.sum_univ_three] at hp
          simp only [b, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hp
          rw [norm_sq_eq_sum, Fin.sum_univ_three]
          change ⟪x, e0⟫ ^ 2 + ⟪x, e1⟫ ^ 2 + ⟪x, e2⟫ ^ 2 = ‖x‖ ^ 2
          rw [real_inner_comm x e0, real_inner_comm x e1, real_inner_comm x e2] at hp
          linarith
        change ‖(WithLp.toLp 2 ![⟪x, e0⟫, ⟪x, e1⟫, ⟪x, e2⟫] : V3)‖ = ‖x‖
        nlinarith [norm_nonneg (WithLp.toLp 2 ![⟪x, e0⟫, ⟪x, e1⟫, ⟪x, e2⟫] : V3), norm_nonneg x] }
    (fun y => by
      refine ⟨y 0 • e0 + y 1 • e1 + y 2 • e2, ?_⟩
      ext i
      fin_cases i <;>
        simp [inner_add_left, real_inner_smul_left, h0, h1, h2,
          h01, h02, h12, real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2])

theorem volume_box_V3 (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≤ b i) :
    (volume : Measure V3) {x : V3 | ∀ i : Fin 3, x i ∈ Ioo (a i) (b i)} =
      ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) := by
  have he := PiLp.volume_preserving_toLp (Fin 3)
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) ⁻¹'
        {x : V3 | ∀ i : Fin 3, x i ∈ Ioo (a i) (b i)} =
      Set.univ.pi fun i => Ioo (a i) (b i) := by
    ext x; simp
  have hmeas : MeasurableSet {x : V3 | ∀ i : Fin 3, x i ∈ Ioo (a i) (b i)} := by
    have : {x : V3 | ∀ i : Fin 3, x i ∈ Ioo (a i) (b i)} =
        ⋂ i : Fin 3, (fun x : V3 => x i) ⁻¹' Ioo (a i) (b i) := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  rw [← he.measure_preimage hmeas.nullMeasurableSet, hpre,
    Real.volume_pi_Ioo, Fin.prod_univ_three,
    ← ENNReal.ofReal_mul (sub_nonneg.2 (hab 0)),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.2 (hab 0)) (sub_nonneg.2 (hab 1)))]

/-- Lebesgue measure of a cylinder of radius `δ` around `v + ℝ e0` intersected with `ball 0 R`
is at most `8 R δ²`. -/
theorem volume_cylinder_inter_ball_le {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (v : V3) {e0 : V3} (he0 : ‖e0‖ = 1) :
    volume {w ∈ ball (0 : V3) R | ‖(v - w) - ⟪v - w, e0⟫ • e0‖ < δ} ≤
      ENNReal.ofReal (8 * R * δ ^ 2) := by
  obtain ⟨e1, e2, h1, h2, h01, h02, h12⟩ := exists_orthonormal_triple he0
  let O := tripleIsometry e0 e1 e2 he0 h1 h2 h01 h02 h12
  have hO0 : ∀ w : V3, O w 0 = ⟪w, e0⟫ := fun w => by simp [O, tripleIsometry]; rfl
  have hO1 : ∀ w : V3, O w 1 = ⟪w, e1⟫ := fun w => by simp [O, tripleIsometry]; rfl
  have hO2 : ∀ w : V3, O w 2 = ⟪w, e2⟫ := fun w => by simp [O, tripleIsometry]; rfl
  let a : Fin 3 → ℝ := ![-R, ⟪v, e1⟫ - δ, ⟪v, e2⟫ - δ]
  let b : Fin 3 → ℝ := ![R, ⟪v, e1⟫ + δ, ⟪v, e2⟫ + δ]
  let box : Set V3 := {x : V3 | ∀ i : Fin 3, x i ∈ Ioo (a i) (b i)}
  have hsub : {w ∈ ball (0 : V3) R | ‖(v - w) - ⟪v - w, e0⟫ • e0‖ < δ} ⊆ O ⁻¹' box := by
    intro w ⟨hwR, hwc⟩ i
    rw [mem_ball_zero_iff] at hwR
    have hcomp : ∀ e : V3, ‖e‖ = 1 → ⟪e0, e⟫ = 0 → |⟪w, e⟫ - ⟪v, e⟫| < δ := by
      intro e he h0e
      have hinner : ⟪(v - w) - ⟪v - w, e0⟫ • e0, e⟫ = ⟪v, e⟫ - ⟪w, e⟫ := by
        rw [inner_sub_left, real_inner_smul_left, h0e, mul_zero, sub_zero, inner_sub_left]
      calc |⟪w, e⟫ - ⟪v, e⟫| = |⟪v, e⟫ - ⟪w, e⟫| := abs_sub_comm _ _
        _ = |⟪(v - w) - ⟪v - w, e0⟫ • e0, e⟫| := by rw [hinner]
        _ ≤ ‖(v - w) - ⟪v - w, e0⟫ • e0‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ = ‖(v - w) - ⟪v - w, e0⟫ • e0‖ := by rw [he, mul_one]
        _ < δ := hwc
    fin_cases i
    · change O w 0 ∈ Ioo (a 0) (b 0)
      rw [hO0]
      change ⟪w, e0⟫ ∈ Ioo (-R) R
      have : |⟪w, e0⟫| < R := by
        calc |⟪w, e0⟫| ≤ ‖w‖ * ‖e0‖ := abs_real_inner_le_norm _ _
          _ = ‖w‖ := by rw [he0, mul_one]
          _ < R := hwR
      exact abs_lt.1 this
    · change O w 1 ∈ Ioo (a 1) (b 1)
      rw [hO1]
      change ⟪w, e1⟫ ∈ Ioo (⟪v, e1⟫ - δ) (⟪v, e1⟫ + δ)
      have := abs_lt.1 (hcomp e1 h1 h01)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · change O w 2 ∈ Ioo (a 2) (b 2)
      rw [hO2]
      change ⟪w, e2⟫ ∈ Ioo (⟪v, e2⟫ - δ) (⟪v, e2⟫ + δ)
      have := abs_lt.1 (hcomp e2 h2 h02)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmp : MeasurePreserving O volume volume := O.measurePreserving
  calc volume {w ∈ ball (0 : V3) R | ‖(v - w) - ⟪v - w, e0⟫ • e0‖ < δ}
      ≤ volume (O ⁻¹' box) := measure_mono hsub
    _ = volume box := hmp.measure_preimage
          (by
            have : box = ⋂ i : Fin 3, (fun x : V3 => x i) ⁻¹' Ioo (a i) (b i) := by
              ext x; simp [box]
            rw [this]
            exact (MeasurableSet.iInter fun i =>
              measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
                |>.nullMeasurableSet)
    _ = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) :=
          volume_box_V3 a b fun i => by fin_cases i <;> simp [a, b] <;> linarith
    _ = ENNReal.ofReal (8 * R * δ ^ 2) := by
          congr 1
          simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring

/-- Lebesgue measure of a slab `{w ∈ ball 0 R | |⟪w - u, e0⟫| < δ}` is at most `8 R² δ`. -/
theorem volume_slab_inter_ball_le {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (u : V3) {e0 : V3} (he0 : ‖e0‖ = 1) :
    volume {w ∈ ball (0 : V3) R | |⟪w - u, e0⟫| < δ} ≤
      ENNReal.ofReal (8 * R ^ 2 * δ) := by
  obtain ⟨e1, e2, h1, h2, h01, h02, h12⟩ := exists_orthonormal_triple he0
  let O := tripleIsometry e0 e1 e2 he0 h1 h2 h01 h02 h12
  have hO0 : ∀ w : V3, O w 0 = ⟪w, e0⟫ := fun w => by simp [O, tripleIsometry]; rfl
  have hO1 : ∀ w : V3, O w 1 = ⟪w, e1⟫ := fun w => by simp [O, tripleIsometry]; rfl
  have hO2 : ∀ w : V3, O w 2 = ⟪w, e2⟫ := fun w => by simp [O, tripleIsometry]; rfl
  let a : Fin 3 → ℝ := ![⟪u, e0⟫ - δ, -R, -R]
  let b : Fin 3 → ℝ := ![⟪u, e0⟫ + δ, R, R]
  let box : Set V3 := {x : V3 | ∀ i : Fin 3, x i ∈ Ioo (a i) (b i)}
  have hsub : {w ∈ ball (0 : V3) R | |⟪w - u, e0⟫| < δ} ⊆ O ⁻¹' box := by
    intro w ⟨hwR, hws⟩ i
    rw [mem_ball_zero_iff] at hwR
    fin_cases i
    · change O w 0 ∈ Ioo (a 0) (b 0)
      rw [hO0]
      change ⟪w, e0⟫ ∈ Ioo (⟪u, e0⟫ - δ) (⟪u, e0⟫ + δ)
      rw [inner_sub_left] at hws
      have := abs_lt.1 hws
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · change O w 1 ∈ Ioo (a 1) (b 1)
      rw [hO1]
      change ⟪w, e1⟫ ∈ Ioo (-R) R
      exact abs_lt.1 (by
        calc |⟪w, e1⟫| ≤ ‖w‖ * ‖e1‖ := abs_real_inner_le_norm _ _
          _ = ‖w‖ := by rw [h1, mul_one]
          _ < R := hwR)
    · change O w 2 ∈ Ioo (a 2) (b 2)
      rw [hO2]
      change ⟪w, e2⟫ ∈ Ioo (-R) R
      exact abs_lt.1 (by
        calc |⟪w, e2⟫| ≤ ‖w‖ * ‖e2‖ := abs_real_inner_le_norm _ _
          _ = ‖w‖ := by rw [h2, mul_one]
          _ < R := hwR)
  have hmp : MeasurePreserving O volume volume := O.measurePreserving
  calc volume {w ∈ ball (0 : V3) R | |⟪w - u, e0⟫| < δ}
      ≤ volume (O ⁻¹' box) := measure_mono hsub
    _ = volume box := hmp.measure_preimage
          (by
            have : box = ⋂ i : Fin 3, (fun x : V3 => x i) ⁻¹' Ioo (a i) (b i) := by
              ext x; simp [box]
            rw [this]
            exact (MeasurableSet.iInter fun i =>
              measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
                |>.nullMeasurableSet)
    _ = ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) :=
          volume_box_V3 a b fun i => by fin_cases i <;> simp [a, b] <;> linarith
    _ = ENNReal.ofReal (8 * R ^ 2 * δ) := by
          congr 1
          simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring

/-! ### Desvillettes–Villani (2000, Part I, Proposition 4): Matrix Coercivity -/

/-- Explicit cylinder radius for the Desvillettes–Villani matrix coercivity theorem. -/
def dvCylRadius (M₀ E₀ H₀ : ℝ) : ℝ :=
  Real.sqrt (nonconcDelta E₀ H₀ (M₀ / 2) / (8 * nonconcRadius E₀ (M₀ / 2)))

/-- Explicit positive coercivity constant in Desvillettes–Villani (2000, Part I, Proposition 4). -/
def dvCoercivityConst (M₀ E₀ H₀ γ : ℝ) : ℝ :=
  let R := nonconcRadius E₀ (M₀ / 2)
  let δ := dvCylRadius M₀ E₀ H₀
  let cPow := min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ))
  let cAniso := min ((18 : ℝ)⁻¹) (δ ^ 2 / (3 + 8 * R ^ 2))
  (M₀ / 2) * cPow * cAniso

theorem dvCylRadius_pos {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) : 0 < dvCylRadius M₀ E₀ H₀ := by
  unfold dvCylRadius
  have hR : 0 < nonconcRadius E₀ (M₀ / 2) := lt_of_lt_of_le zero_lt_one (one_le_nonconcRadius _ _)
  have hη : 0 < nonconcDelta E₀ H₀ (M₀ / 2) := nonconcDelta_pos E₀ H₀ (half_pos hM₀)
  exact Real.sqrt_pos.2 (by positivity)

theorem dvCoercivityConst_pos {M₀ E₀ H₀ γ : ℝ} (hM₀ : 0 < M₀) :
    0 < dvCoercivityConst M₀ E₀ H₀ γ := by
  unfold dvCoercivityConst
  have hR : 0 < nonconcRadius E₀ (M₀ / 2) := lt_of_lt_of_le zero_lt_one (one_le_nonconcRadius _ _)
  have hδ : 0 < dvCylRadius M₀ E₀ H₀ := dvCylRadius_pos hM₀
  have hcPow : 0 < min (nonconcRadius E₀ (M₀ / 2) ^ γ)
      (min (((4 : ℝ)⁻¹) ^ γ) ((dvCylRadius M₀ E₀ H₀ / (1 + 2 * nonconcRadius E₀ (M₀ / 2))) ^ γ)) :=
    lt_min (Real.rpow_pos_of_pos hR γ)
      (lt_min (Real.rpow_pos_of_pos (by norm_num) γ)
        (Real.rpow_pos_of_pos (by positivity) γ))
  have hcAniso : 0 < min ((18 : ℝ)⁻¹)
      (dvCylRadius M₀ E₀ H₀ ^ 2 / (3 + 8 * nonconcRadius E₀ (M₀ / 2) ^ 2)) :=
    lt_min (by norm_num) (by positivity)
  positivity

/-- Lower bound on `‖v - w‖^γ` for `w ∈ ball 0 R` with `‖v - w‖ ≥ δ` (uniform in `γ : ℝ`). -/
theorem norm_sub_rpow_ge {R δ γ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) {v w : V3}
    (hwR : ‖w‖ < R) (hvw : δ ≤ ‖v - w‖) :
    min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ)) * (1 + ‖v‖) ^ γ ≤
      ‖v - w‖ ^ γ := by
  have hpos : 0 < ‖v - w‖ := lt_of_lt_of_le hδ hvw
  have h1v : 0 < 1 + ‖v‖ := by positivity
  by_cases hγ : γ ≤ 0
  · have hup : ‖v - w‖ ≤ R * (1 + ‖v‖) := by
      calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
        _ ≤ ‖v‖ + R := by linarith
        _ ≤ R * ‖v‖ + R := by nlinarith [norm_nonneg v]
        _ = R * (1 + ‖v‖) := by ring
    calc min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ)) * (1 + ‖v‖) ^ γ
        ≤ R ^ γ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg h1v.le γ)
      _ = (R * (1 + ‖v‖)) ^ γ := (Real.mul_rpow (by linarith) h1v.le).symm
      _ ≤ ‖v - w‖ ^ γ := Real.rpow_le_rpow_of_nonpos hpos hup hγ
  · push Not at hγ
    by_cases hv : 2 * R ≤ ‖v‖
    · have hlb : (4 : ℝ)⁻¹ * (1 + ‖v‖) ≤ ‖v - w‖ := by
        have htri : ‖v‖ - ‖w‖ ≤ ‖v - w‖ := norm_sub_norm_le v w
        linarith
      calc min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ)) * (1 + ‖v‖) ^ γ
          ≤ ((4 : ℝ)⁻¹) ^ γ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_right
              ((min_le_right _ _).trans (min_le_left _ _)) (Real.rpow_nonneg h1v.le γ)
        _ = ((4 : ℝ)⁻¹ * (1 + ‖v‖)) ^ γ := (Real.mul_rpow (by norm_num) h1v.le).symm
        _ ≤ ‖v - w‖ ^ γ := Real.rpow_le_rpow (by positivity) hlb hγ.le
    · push Not at hv
      have hlb : (δ / (1 + 2 * R)) * (1 + ‖v‖) ≤ ‖v - w‖ := by
        calc (δ / (1 + 2 * R)) * (1 + ‖v‖)
            ≤ (δ / (1 + 2 * R)) * (1 + 2 * R) := by gcongr
          _ = δ := by field_simp
          _ ≤ ‖v - w‖ := hvw
      calc min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ)) * (1 + ‖v‖) ^ γ
          ≤ (δ / (1 + 2 * R)) ^ γ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_right
              ((min_le_right _ _).trans (min_le_right _ _)) (Real.rpow_nonneg h1v.le γ)
        _ = ((δ / (1 + 2 * R)) * (1 + ‖v‖)) ^ γ := (Real.mul_rpow (by positivity) h1v.le).symm
        _ ≤ ‖v - w‖ ^ γ := Real.rpow_le_rpow (by positivity) hlb hγ.le

/-- **Desvillettes–Villani (2000, Part I, Proposition 4), anisotropic `lintegral` form.**
For all `γ ∈ ℝ` (in particular all `γ ∈ [-3, 1]`), nonnegative integrable `f` with `mass f ≥ M₀`,
`energy f ≤ E₀`, `entropy f ≤ H₀`, and all `v ≠ 0`, `ξ ∈ ℝ³`, the convolved diffusion matrix
satisfies `ξᵀ (a^γ * f)(v) ξ ≥ C (1 + ‖v‖)^γ (‖ξ_∥‖² + (1 + ‖v‖)² ‖ξ_⊥‖²)`. -/
theorem dv_matrix_coercivity_anisotropic_lintegral (γ : ℝ) {f : V3 → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hf : Integrable f) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * f w)
    (hH : Integrable fun w : V3 => f w * Real.log (f w))
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    {v : V3} (hv : v ≠ 0) (ξ : V3) :
    let ξpar : V3 := (⟪ξ, v⟫ / ‖v‖ ^ 2) • v
    let ξperp : V3 := ξ - ξpar
    ENNReal.ofReal (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ *
        (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)) ≤
      ∫⁻ w : V3, ENNReal.ofReal (landauQuadForm γ (v - w) ξ * f w) := by
  intro ξpar ξperp
  by_cases hξ : ξ = 0
  · subst hξ
    simp [ξpar, ξperp]
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set R := nonconcRadius E₀ (M₀ / 2)
  set δ := dvCylRadius M₀ E₀ H₀
  set cPow := min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ))
  set cAniso := min ((18 : ℝ)⁻¹) (δ ^ 2 / (3 + 8 * R ^ 2))
  have hR1 : 1 ≤ R := one_le_nonconcRadius E₀ (M₀ / 2)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hδpos : 0 < δ := dvCylRadius_pos hM₀
  let e0 : V3 := ‖ξ‖⁻¹ • ξ
  have he0 : ‖e0‖ = 1 := norm_smul_inv_norm hξ
  let cyl : Set V3 := {w ∈ ball (0 : V3) R | ‖(v - w) - ⟪v - w, e0⟫ • e0‖ < δ}
  have hcyl_m : MeasurableSet cyl := by
    have hsub : Continuous fun w : V3 => v - w := continuous_const.sub continuous_id
    have hinn : Continuous fun w : V3 => ⟪v - w, e0⟫ := hsub.inner continuous_const
    have hsmul : Continuous fun w : V3 => ⟪v - w, e0⟫ • e0 := hinn.smul continuous_const
    have hcont : Continuous fun w : V3 => ‖(v - w) - ⟪v - w, e0⟫ • e0‖ :=
      continuous_norm.comp (hsub.sub hsmul)
    exact measurableSet_ball.inter (isOpen_lt hcont continuous_const).measurableSet
  have hcyl_vol : volume cyl ≤ ENNReal.ofReal (nonconcDelta E₀ H₀ (M₀ / 2)) := by
    have h := volume_cylinder_inter_ball_le hRpos hδpos v he0
    have heq : 8 * R * δ ^ 2 = nonconcDelta E₀ H₀ (M₀ / 2) := by
      have hη : 0 ≤ nonconcDelta E₀ H₀ (M₀ / 2) := (nonconcDelta_pos E₀ H₀ (half_pos hM₀)).le
      change 8 * R * Real.sqrt (nonconcDelta E₀ H₀ (M₀ / 2) / (8 * R)) ^ 2 = _
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    rwa [heq] at h
  have hmass := nonconcentration_ball_diff_lintegral hf0 hf hE hH hE₀ (half_pos hM₀)
    hM_le hE_le hH_le hcyl_m hcyl_vol
  rw [show M₀ - M₀ / 2 = M₀ / 2 by ring] at hmass
  have hpt : ∀ w ∈ ball (0 : V3) R \ cyl,
      ENNReal.ofReal (cPow * cAniso * (1 + ‖v‖) ^ γ *
          (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) * f w) ≤
        ENNReal.ofReal (landauQuadForm γ (v - w) ξ * f w) := by
    intro w ⟨hwR, hwnotcyl⟩
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right ?_ (hf0 w)
    have hdist : δ ≤ ‖(v - w) - ⟪v - w, e0⟫ • e0‖ := by
      by_contra hlt
      push Not at hlt
      exact hwnotcyl ⟨hwR, hlt⟩
    have hnorm_orth : ‖(v - w) - ⟪v - w, e0⟫ • e0‖ ^ 2 * ‖ξ‖ ^ 2 =
        ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he0, mul_one, sq_abs,
        real_inner_smul_right]
      have hinner : ⟪v - w, e0⟫ * ‖ξ‖ = ⟪v - w, ξ⟫ := by
        simp only [e0, real_inner_smul_right]; field_simp
      rw [← hinner]
      ring
    have hvw_lb : δ ≤ ‖v - w‖ := by
      have hle : ‖(v - w) - ⟪v - w, e0⟫ • e0‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
        set c : ℝ := ⟪v - w, e0⟫
        have hsq : ‖(v - w) - c • e0‖ ^ 2 = ‖v - w‖ ^ 2 - c ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he0,
            mul_one, sq_abs]
          change ‖v - w‖ ^ 2 - 2 * (c * c) + c ^ 2 = ‖v - w‖ ^ 2 - c ^ 2
          ring
        linarith [sq_nonneg c]
      nlinarith [norm_nonneg (v - w)]
    have hpow := norm_sub_rpow_ge (γ := γ) hR1 hδpos (mem_ball_zero_iff.1 hwR) hvw_lb
    have hiso : δ ^ 2 * ‖ξ‖ ^ 2 ≤ ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := by
      rw [← hnorm_orth]
      gcongr
    have hpar_orth : ⟪ξpar, ξperp⟫ = 0 := by
      simp only [ξperp, ξpar, inner_sub_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm v ξ]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hξ_pyth : ‖ξ‖ ^ 2 = ‖ξpar‖ ^ 2 + ‖ξperp‖ ^ 2 := by
      have hadd : ξ = ξpar + ξperp := by simp [ξperp]
      conv_lhs => rw [hadd]
      rw [norm_add_sq_real, hpar_orth, mul_zero, add_zero]
    have hv_perp : ⟪v, ξperp⟫ = 0 := by
      simp only [ξperp, ξpar, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm v ξ]
      have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have haniso : cAniso * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) ≤
        ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := by
      by_cases hcase : 2 * R * ‖ξ‖ ≤ ‖v‖ * ‖ξperp‖
      · have hcross_eq : ∀ a b : V3, ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
          intro a b
          rw [norm_sq_mul_sub_inner_sq_eq_sum_lt, norm_sq_eq_sum, Fin.sum_univ_three]
          simp only [cross3, crossComp]
          change (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
            (a 0 * b 1 - a 1 * b 0) ^ 2 = _
          ring
        have hcross_sub : cross3 (v - w) ξ = cross3 v ξperp - cross3 w ξ := by
          have hvpar : cross3 v ξpar = 0 := by
            ext i; fin_cases i <;>
              simp [cross3, ξpar] <;> ring
          ext i
          fin_cases i <;>
            simp [cross3, ξperp] at hvpar ⊢ <;>
            obtain ⟨h0, h1, h2⟩ := hvpar <;>
            linarith
        have hnvp : ‖cross3 v ξperp‖ = ‖v‖ * ‖ξperp‖ := by
          have h := hcross_eq v ξperp
          rw [hv_perp] at h
          have hsq : ‖cross3 v ξperp‖ ^ 2 = (‖v‖ * ‖ξperp‖) ^ 2 := by
            rw [mul_pow]; linarith only [h]
          exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg ξperp))).1 hsq
        have hnwξ : ‖cross3 w ξ‖ ≤ R * ‖ξ‖ := by
          have h := hcross_eq w ξ
          have hsq : ‖cross3 w ξ‖ ^ 2 ≤ (R * ‖ξ‖) ^ 2 := by
            have hwle : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hwR).le
            have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwle 2
            have hm : ‖w‖ ^ 2 * ‖ξ‖ ^ 2 ≤ R ^ 2 * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hw2 (sq_nonneg ‖ξ‖)
            rw [mul_pow]
            linarith only [h, hm, sq_nonneg ⟪w, ξ⟫]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hRpos.le hξn.le)).1 hsq
        have hlb_c : ‖v‖ * ‖ξperp‖ / 2 ≤ ‖cross3 (v - w) ξ‖ := by
          rw [hcross_sub]
          have htri := norm_sub_norm_le (cross3 v ξperp) (cross3 w ξ)
          linarith only [htri, hnvp, hnwξ, hcase]
        have hv_ge : 2 * R ≤ ‖v‖ := by
          have hple : ‖ξperp‖ ≤ ‖ξ‖ := by
            have hsq : ‖ξperp‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
              linarith only [hξ_pyth, sq_nonneg ‖ξpar‖]
            exact (sq_le_sq₀ (norm_nonneg ξperp) (norm_nonneg ξ)).1 hsq
          have h1 : 2 * R * ‖ξ‖ ≤ ‖v‖ * ‖ξ‖ :=
            hcase.trans (mul_le_mul_of_nonneg_left hple (norm_nonneg v))
          exact le_of_mul_le_mul_right h1 hξn
        have hv_cmp : 2 / 3 * (1 + ‖v‖) ≤ ‖v‖ := by
          linarith only [hR1, hv_ge]
        have hsq1 : (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 / 9 ≤ ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := by
          rw [← hcross_eq]
          have h1 : (‖v‖ * ‖ξperp‖ / 2) ^ 2 ≤ ‖cross3 (v - w) ξ‖ ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg ξperp)) (by norm_num))
              hlb_c 2
          have h2 : (2 / 3 * (1 + ‖v‖)) ^ 2 ≤ ‖v‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (by linarith only [norm_nonneg v])) hv_cmp 2
          have h3 : (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 / 9 ≤ (‖v‖ * ‖ξperp‖ / 2) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖ξperp‖)
            have hl : (2 / 3 * (1 + ‖v‖)) ^ 2 * ‖ξperp‖ ^ 2 =
                4 * ((1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 / 9) := by ring
            have hr : ‖v‖ ^ 2 * ‖ξperp‖ ^ 2 = 4 * (‖v‖ * ‖ξperp‖ / 2) ^ 2 := by ring
            linarith only [hmul, hl, hr]
          exact h3.trans h1
        have hpar_le : ‖ξpar‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 := by
          have h1 : (2 * R * ‖ξ‖) ^ 2 ≤ (‖v‖ * ‖ξperp‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hRpos.le) hξn.le) hcase 2
          have h2 : ‖ξpar‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith only [hξ_pyth, sq_nonneg ‖ξperp‖]
          have h3 : ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg v) (by linarith only []) 2
          have h4 : 1 ≤ 4 * R ^ 2 := by
            have hRsq : 1 ≤ R ^ 2 := by nlinarith only [hR1]
            linarith only [hRsq]
          calc ‖ξpar‖ ^ 2 ≤ 1 * ‖ξ‖ ^ 2 := by linarith only [h2]
            _ ≤ (4 * R ^ 2) * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖ξ‖)
            _ = (2 * R * ‖ξ‖) ^ 2 := by ring
            _ ≤ (‖v‖ * ‖ξperp‖) ^ 2 := h1
            _ = ‖v‖ ^ 2 * ‖ξperp‖ ^ 2 := mul_pow _ _ _
            _ ≤ (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖ξperp‖)
        calc cAniso * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)
            ≤ (18 : ℝ)⁻¹ * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _)
                (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          _ ≤ (18 : ℝ)⁻¹ * (2 * (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [hpar_le]) (by norm_num)
          _ = (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 / 9 := by ring
          _ ≤ ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := hsq1
      · push Not at hcase
        have hv_perp_sq : ‖v‖ ^ 2 * ‖ξperp‖ ^ 2 ≤ 4 * R ^ 2 * ‖ξ‖ ^ 2 := by
          have h1 : (‖v‖ * ‖ξperp‖) ^ 2 ≤ (2 * R * ‖ξ‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg v) (norm_nonneg ξperp)) hcase.le 2
          have hl : (‖v‖ * ‖ξperp‖) ^ 2 = ‖v‖ ^ 2 * ‖ξperp‖ ^ 2 := mul_pow _ _ _
          have hr : (2 * R * ‖ξ‖) ^ 2 = 4 * R ^ 2 * ‖ξ‖ ^ 2 := by ring
          linarith only [h1, hl, hr]
        have hbound : ‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 ≤ (3 + 8 * R ^ 2) * ‖ξ‖ ^ 2 := by
          have h1 : (1 + ‖v‖) ^ 2 ≤ 2 + 2 * ‖v‖ ^ 2 := by
            linarith only [sq_nonneg (1 - ‖v‖)]
          have h2 : (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 ≤ (2 + 2 * ‖v‖ ^ 2) * ‖ξperp‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ξperp‖)
          have h3 : (2 + 2 * ‖v‖ ^ 2) * ‖ξperp‖ ^ 2 =
              2 * ‖ξperp‖ ^ 2 + 2 * (‖v‖ ^ 2 * ‖ξperp‖ ^ 2) := by ring
          linarith only [hξ_pyth, h2, h3, hv_perp_sq, sq_nonneg ‖ξpar‖, sq_nonneg ‖ξperp‖]
        calc cAniso * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)
            ≤ (δ ^ 2 / (3 + 8 * R ^ 2)) * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _)
                (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          _ ≤ (δ ^ 2 / (3 + 8 * R ^ 2)) * ((3 + 8 * R ^ 2) * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbound (div_nonneg (sq_nonneg δ) (by positivity))
          _ = δ ^ 2 * ‖ξ‖ ^ 2 := by field_simp
          _ ≤ ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := hiso
    rw [landauQuadForm_eq_norm]
    have hcPow_nn : 0 ≤ cPow := le_of_lt (lt_min (Real.rpow_pos_of_pos hRpos γ)
      (lt_min (Real.rpow_pos_of_pos (by norm_num) γ)
        (Real.rpow_pos_of_pos (by positivity) γ)))
    have hcAniso_nn : 0 ≤ cAniso := le_of_lt (lt_min (by norm_num) (by positivity))
    calc cPow * cAniso * (1 + ‖v‖) ^ γ * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)
        = (cPow * (1 + ‖v‖) ^ γ) * (cAniso * (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)) := by ring
      _ ≤ ‖v - w‖ ^ γ * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) :=
          mul_le_mul hpow haniso (by positivity) (Real.rpow_nonneg (norm_nonneg _) γ)
  calc ENNReal.ofReal (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ *
          (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2))
      = ENNReal.ofReal (cPow * cAniso * (1 + ‖v‖) ^ γ *
          (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)) * ENNReal.ofReal (M₀ / 2) := by
        rw [← ENNReal.ofReal_mul (by
          have : 0 ≤ cPow := le_of_lt (lt_min (Real.rpow_pos_of_pos hRpos γ)
            (lt_min (Real.rpow_pos_of_pos (by norm_num) γ)
              (Real.rpow_pos_of_pos (by positivity) γ)))
          have : 0 ≤ cAniso := le_of_lt (lt_min (by norm_num) (by positivity))
          positivity)]
        congr 1; simp only [dvCoercivityConst]; ring
    _ ≤ ENNReal.ofReal (cPow * cAniso * (1 + ‖v‖) ^ γ *
          (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2)) *
          ∫⁻ w in ball (0 : V3) R \ cyl, ENNReal.ofReal (f w) := by gcongr
    _ = ∫⁻ w in ball (0 : V3) R \ cyl, ENNReal.ofReal (cPow * cAniso * (1 + ‖v‖) ^ γ *
          (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) * f w) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        rw [← ENNReal.ofReal_mul (by
          have : 0 ≤ cPow := le_of_lt (lt_min (Real.rpow_pos_of_pos hRpos γ)
            (lt_min (Real.rpow_pos_of_pos (by norm_num) γ)
              (Real.rpow_pos_of_pos (by positivity) γ)))
          have : 0 ≤ cAniso := le_of_lt (lt_min (by norm_num) (by positivity))
          positivity)]
    _ ≤ ∫⁻ w in ball (0 : V3) R \ cyl, ENNReal.ofReal (landauQuadForm γ (v - w) ξ * f w) :=
        setLIntegral_mono' (measurableSet_ball.diff hcyl_m) hpt
    _ ≤ ∫⁻ w : V3, ENNReal.ofReal (landauQuadForm γ (v - w) ξ * f w) :=
        setLIntegral_le_lintegral _ _

/-- **Desvillettes–Villani (2000, Part I, Proposition 4), isotropic `lintegral` form.**
Holds for all `v, ξ ∈ ℝ³` (including `v = 0`) and all `γ ∈ ℝ` (including `γ ∈ [-3, 1]`). -/
theorem dv_matrix_coercivity_isotropic_lintegral (γ : ℝ) {f : V3 → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hf : Integrable f) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * f w)
    (hH : Integrable fun w : V3 => f w * Real.log (f w))
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    (v ξ : V3) :
    ENNReal.ofReal (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ * ‖ξ‖ ^ 2) ≤
      ∫⁻ w : V3, ENNReal.ofReal (landauQuadForm γ (v - w) ξ * f w) := by
  by_cases hv : v = 0
  · subst hv
    by_cases hξ : ξ = 0
    · subst hξ; simp
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set R := nonconcRadius E₀ (M₀ / 2)
    set δ := dvCylRadius M₀ E₀ H₀
    set cPow := min (R ^ γ) (min (((4 : ℝ)⁻¹) ^ γ) ((δ / (1 + 2 * R)) ^ γ))
    set cAniso := min ((18 : ℝ)⁻¹) (δ ^ 2 / (3 + 8 * R ^ 2))
    have hR1 : 1 ≤ R := one_le_nonconcRadius E₀ (M₀ / 2)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hδpos : 0 < δ := dvCylRadius_pos hM₀
    let e0 : V3 := ‖ξ‖⁻¹ • ξ
    have he0 : ‖e0‖ = 1 := norm_smul_inv_norm hξ
    let cyl : Set V3 := {w ∈ ball (0 : V3) R | ‖((0 : V3) - w) - ⟪(0 : V3) - w, e0⟫ • e0‖ < δ}
    have hcyl_m : MeasurableSet cyl := by
      have hsub : Continuous fun w : V3 => (0 : V3) - w := continuous_const.sub continuous_id
      have hinn : Continuous fun w : V3 => ⟪(0 : V3) - w, e0⟫ := hsub.inner continuous_const
      have hsmul : Continuous fun w : V3 => ⟪(0 : V3) - w, e0⟫ • e0 := hinn.smul continuous_const
      have hcont : Continuous fun w : V3 => ‖((0 : V3) - w) - ⟪(0 : V3) - w, e0⟫ • e0‖ :=
        continuous_norm.comp (hsub.sub hsmul)
      exact measurableSet_ball.inter (isOpen_lt hcont continuous_const).measurableSet
    have hcyl_vol : volume cyl ≤ ENNReal.ofReal (nonconcDelta E₀ H₀ (M₀ / 2)) := by
      have h := volume_cylinder_inter_ball_le hRpos hδpos 0 he0
      have heq : 8 * R * δ ^ 2 = nonconcDelta E₀ H₀ (M₀ / 2) := by
        have hη : 0 ≤ nonconcDelta E₀ H₀ (M₀ / 2) := (nonconcDelta_pos E₀ H₀ (half_pos hM₀)).le
        change 8 * R * Real.sqrt (nonconcDelta E₀ H₀ (M₀ / 2) / (8 * R)) ^ 2 = _
        rw [Real.sq_sqrt (by positivity)]; field_simp
      rwa [heq] at h
    have hmass := nonconcentration_ball_diff_lintegral hf0 hf hE hH hE₀ (half_pos hM₀)
      hM_le hE_le hH_le hcyl_m hcyl_vol
    rw [show M₀ - M₀ / 2 = M₀ / 2 by ring] at hmass
    have hcPow_nn : 0 ≤ cPow := le_of_lt (lt_min (Real.rpow_pos_of_pos hRpos γ)
      (lt_min (Real.rpow_pos_of_pos (by norm_num) γ)
        (Real.rpow_pos_of_pos (by positivity) γ)))
    have hcAniso_le : cAniso ≤ δ ^ 2 := by
      calc cAniso ≤ δ ^ 2 / (3 + 8 * R ^ 2) := min_le_right _ _
        _ ≤ δ ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg δ) zero_lt_one (by nlinarith [sq_nonneg R])
        _ = δ ^ 2 := div_one _
    have hcAniso_nn : 0 ≤ cAniso := le_of_lt (lt_min (by norm_num) (by positivity))
    calc ENNReal.ofReal (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖(0 : V3)‖) ^ γ * ‖ξ‖ ^ 2)
        = ENNReal.ofReal (cPow * cAniso * ‖ξ‖ ^ 2) * ENNReal.ofReal (M₀ / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp [dvCoercivityConst]; ring
      _ ≤ ENNReal.ofReal (cPow * cAniso * ‖ξ‖ ^ 2) *
            ∫⁻ w in ball (0 : V3) R \ cyl, ENNReal.ofReal (f w) := by gcongr
      _ = ∫⁻ w in ball (0 : V3) R \ cyl, ENNReal.ofReal (cPow * cAniso * ‖ξ‖ ^ 2 * f w) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ∫⁻ w in ball (0 : V3) R \ cyl, ENNReal.ofReal (landauQuadForm γ ((0 : V3) - w) ξ * f w) := by
          refine setLIntegral_mono' (measurableSet_ball.diff hcyl_m) fun w ⟨hwR, hwnotcyl⟩ => ?_
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_right ?_ (hf0 w)
          have hdist : δ ≤ ‖((0 : V3) - w) - ⟪(0 : V3) - w, e0⟫ • e0‖ := by
            by_contra hlt; push Not at hlt; exact hwnotcyl ⟨hwR, hlt⟩
          have hvw_lb : δ ≤ ‖(0 : V3) - w‖ := by
            have hle : ‖((0 : V3) - w) - ⟪(0 : V3) - w, e0⟫ • e0‖ ^ 2 ≤ ‖(0 : V3) - w‖ ^ 2 := by
              set c : ℝ := ⟪(0 : V3) - w, e0⟫
              have hsq : ‖((0 : V3) - w) - c • e0‖ ^ 2 = ‖(0 : V3) - w‖ ^ 2 - c ^ 2 := by
                rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he0,
                  mul_one, sq_abs]
                change ‖(0 : V3) - w‖ ^ 2 - 2 * (c * c) + c ^ 2 = ‖(0 : V3) - w‖ ^ 2 - c ^ 2
                ring
              linarith [sq_nonneg c]
            nlinarith [norm_nonneg ((0 : V3) - w)]
          have hpow := norm_sub_rpow_ge (γ := γ) hR1 hδpos (mem_ball_zero_iff.1 hwR) hvw_lb
          simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at hpow
          have hiso : δ ^ 2 * ‖ξ‖ ^ 2 ≤
              ‖(0 : V3) - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪(0 : V3) - w, ξ⟫ ^ 2 := by
            have hnorm_orth : ‖((0 : V3) - w) - ⟪(0 : V3) - w, e0⟫ • e0‖ ^ 2 * ‖ξ‖ ^ 2 =
                ‖(0 : V3) - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪(0 : V3) - w, ξ⟫ ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he0, mul_one, sq_abs,
                real_inner_smul_right]
              have hinner : ⟪(0 : V3) - w, e0⟫ * ‖ξ‖ = ⟪(0 : V3) - w, ξ⟫ := by
                simp only [e0, real_inner_smul_right]; field_simp
              rw [← hinner]; ring
            rw [← hnorm_orth]; gcongr
          rw [landauQuadForm_eq_norm]
          calc cPow * cAniso * ‖ξ‖ ^ 2 ≤ cPow * (δ ^ 2 * ‖ξ‖ ^ 2) := by
                have := mul_le_mul_of_nonneg_left hcAniso_le hcPow_nn
                have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖ξ‖)
                linarith
            _ ≤ ‖(0 : V3) - w‖ ^ γ * (‖(0 : V3) - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪(0 : V3) - w, ξ⟫ ^ 2) :=
                mul_le_mul hpow hiso (by positivity) (Real.rpow_nonneg (norm_nonneg _) γ)
      _ ≤ ∫⁻ w : V3, ENNReal.ofReal (landauQuadForm γ ((0 : V3) - w) ξ * f w) :=
          setLIntegral_le_lintegral _ _
  · have han := dv_matrix_coercivity_anisotropic_lintegral γ hf0 hf hE hH hM₀ hE₀ hM_le hE_le hH_le hv ξ
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) han
    let ξpar : V3 := (⟪ξ, v⟫ / ‖v‖ ^ 2) • v
    let ξperp : V3 := ξ - ξpar
    have hpar_orth : ⟪ξpar, ξperp⟫ = 0 := by
      simp only [ξperp, ξpar, inner_sub_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm v ξ]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hpyth : ‖ξ‖ ^ 2 = ‖ξpar‖ ^ 2 + ‖ξperp‖ ^ 2 := by
      have hadd : ξ = ξpar + ξperp := by simp [ξperp]
      conv_lhs => rw [hadd]
      rw [norm_add_sq_real, hpar_orth, mul_zero, add_zero]
    have h1 : ‖ξ‖ ^ 2 ≤ ‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2 := by
      rw [hpyth]
      have : 1 ≤ (1 + ‖v‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg v])
      nlinarith [sq_nonneg ‖ξperp‖]
    exact mul_le_mul_of_nonneg_left h1
      (mul_nonneg (dvCoercivityConst_pos hM₀).le (Real.rpow_nonneg (by positivity) γ))

/-- **Desvillettes–Villani (2000, Part I, Proposition 4), anisotropic Bochner-integral form.** -/
theorem dv_matrix_coercivity_anisotropic (γ : ℝ) {f : V3 → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hf : Integrable f) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * f w)
    (hH : Integrable fun w : V3 => f w * Real.log (f w))
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    {v : V3} (hv : v ≠ 0) (ξ : V3)
    (hconv : Integrable fun w : V3 => landauQuadForm γ (v - w) ξ * f w) :
    let ξpar : V3 := (⟪ξ, v⟫ / ‖v‖ ^ 2) • v
    let ξperp : V3 := ξ - ξpar
    dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ *
        (‖ξpar‖ ^ 2 + (1 + ‖v‖) ^ 2 * ‖ξperp‖ ^ 2) ≤
      convolvedLandauQuadForm γ f v ξ := by
  intro ξpar ξperp
  have h := dv_matrix_coercivity_anisotropic_lintegral γ hf0 hf hE hH hM₀ hE₀ hM_le hE_le hH_le hv ξ
  rw [← ofReal_integral_eq_lintegral_ofReal hconv
    (ae_of_all _ fun w => mul_nonneg (landauQuadForm_nonneg _ _ _) (hf0 w))] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun w => mul_nonneg (landauQuadForm_nonneg _ _ _) (hf0 w))).1 h

/-- **Desvillettes–Villani (2000, Part I, Proposition 4), isotropic Bochner-integral form.** -/
theorem dv_matrix_coercivity_isotropic (γ : ℝ) {f : V3 → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hf : Integrable f) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * f w)
    (hH : Integrable fun w : V3 => f w * Real.log (f w))
    {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    (v ξ : V3)
    (hconv : Integrable fun w : V3 => landauQuadForm γ (v - w) ξ * f w) :
    dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ * ‖ξ‖ ^ 2 ≤
      convolvedLandauQuadForm γ f v ξ := by
  have h := dv_matrix_coercivity_isotropic_lintegral γ hf0 hf hE hH hM₀ hE₀ hM_le hE_le hH_le v ξ
  rw [← ofReal_integral_eq_lintegral_ofReal hconv
    (ae_of_all _ fun w => mul_nonneg (landauQuadForm_nonneg _ _ _) (hf0 w))] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun w => mul_nonneg (landauQuadForm_nonneg _ _ _) (hf0 w))).1 h

/-! ### Weighted covariance matrix and uniform eigenvalue lower bound -/

/-- Explicit slab thickness for the uniform covariance eigenvalue lower bound. -/
def covSlabDelta (M₀ E₀ H₀ : ℝ) : ℝ :=
  nonconcDelta E₀ H₀ (M₀ / 2) / (8 * nonconcRadius E₀ (M₀ / 2) ^ 2)

/-- Explicit uniform lower bound on the smallest eigenvalue of the weighted covariance matrix. -/
def covEigLower (M₀ M₁ E₀ H₀ α : ℝ) : ℝ :=
  let R := nonconcRadius E₀ (M₀ / 2)
  let δ := covSlabDelta M₀ E₀ H₀
  M₁⁻¹ * (1 + R ^ 2) ^ α * δ ^ 2 * (M₀ / 2)

theorem covSlabDelta_pos {M₀ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) : 0 < covSlabDelta M₀ E₀ H₀ := by
  unfold covSlabDelta
  have hR : 0 < nonconcRadius E₀ (M₀ / 2) := lt_of_lt_of_le zero_lt_one (one_le_nonconcRadius _ _)
  have hη : 0 < nonconcDelta E₀ H₀ (M₀ / 2) := nonconcDelta_pos E₀ H₀ (half_pos hM₀)
  positivity

theorem covEigLower_pos {M₀ M₁ E₀ H₀ α : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    0 < covEigLower M₀ M₁ E₀ H₀ α := by
  unfold covEigLower
  have hR : 0 < nonconcRadius E₀ (M₀ / 2) := lt_of_lt_of_le zero_lt_one (one_le_nonconcRadius _ _)
  have hδ : 0 < covSlabDelta M₀ E₀ H₀ := covSlabDelta_pos hM₀
  have hpow : 0 < (1 + nonconcRadius E₀ (M₀ / 2) ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) α
  positivity

/-- Covariance matrix of a nonnegative weight density `h : V3 → ℝ`. -/
def covMatrix (h : V3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (mass h)⁻¹ * ∫ w : V3, (w i - meanVelocity h i) * (w j - meanVelocity h j) * h w

theorem covMatrix_isSymm (h : V3 → ℝ) : (covMatrix h).IsSymm := by
  ext i j
  simp only [covMatrix, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => by ring)

theorem covMatrix_isHermitian (h : V3 → ℝ) : (covMatrix h).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (covMatrix_isSymm h).eq

theorem integrable_coord_mul {h : V3 → ℝ} (hh0 : ∀ w, 0 ≤ h w)
    (hh : Integrable h) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w) (i : Fin 3) :
    Integrable fun w : V3 => w i * h w := by
  refine (hh.add hE).mono'
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh0 w)]
  have hwi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hsq : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  simp only [Pi.add_apply]
  nlinarith [hh0 w]

theorem integrable_smul_id_mul {h : V3 → ℝ} (hh0 : ∀ w, 0 ≤ h w)
    (hh : Integrable h) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w) :
    Integrable fun w : V3 => h w • w := by
  refine (hh.add hE).mono'
    (hh.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hh0 w)]
  have hsq : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  simp only [Pi.add_apply]
  nlinarith [hh0 w]

theorem integrable_centered_prod {h : V3 → ℝ} (hh0 : ∀ w, 0 ≤ h w)
    (hh : Integrable h) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w) (u : V3) (i j : Fin 3) :
    Integrable fun w : V3 => (w i - u i) * (w j - u j) * h w := by
  let hc : ℝ := 2 + 2 * ‖u‖ ^ 2
  refine ((hh.add hE).const_mul hc).mono'
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const)).aestronglyMeasurable.mul
      hh.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hh0 w)]
  have hi : |w i - u i| ≤ ‖w‖ + ‖u‖ :=
    (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i))
  have hj : |w j - u j| ≤ ‖w‖ + ‖u‖ :=
    (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j))
  have hsq : (‖w‖ + ‖u‖) ^ 2 ≤ hc * (1 + ‖w‖ ^ 2) := by
    simp only [hc]
    nlinarith [sq_nonneg (‖w‖ - ‖u‖), sq_nonneg ‖w‖, sq_nonneg ‖u‖]
  have hmul : |w i - u i| * |w j - u j| ≤ (‖w‖ + ‖u‖) ^ 2 := by
    rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  simp only [Pi.add_apply]
  calc |w i - u i| * |w j - u j| * h w ≤ hc * (1 + ‖w‖ ^ 2) * h w :=
        mul_le_mul_of_nonneg_right (hmul.trans hsq) (hh0 w)
    _ = hc * (h w + ‖w‖ ^ 2 * h w) := by ring

theorem covMatrix_quad_eq {h : V3 → ℝ} (hh0 : ∀ w, 0 ≤ h w)
    (hh : Integrable h) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w) (e : V3) :
    star e.ofLp ⬝ᵥ (covMatrix h *ᵥ e.ofLp) =
      (mass h)⁻¹ * ∫ w : V3, ⟪w - meanVelocity h, e⟫ ^ 2 * h w := by
  have hint := fun i j => integrable_centered_prod hh0 hh hE (meanVelocity h) i j
  have hlhs : star e.ofLp ⬝ᵥ (covMatrix h *ᵥ e.ofLp) =
      (mass h)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
        e i * e j * ∫ w : V3, (w i - meanVelocity h i) * (w j - meanVelocity h j) * h w := by
    simp only [dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs]
  congr 1
  simp_rw [← integral_const_mul]
  have hsum_j : ∀ i : Fin 3,
      ∑ j : Fin 3, ∫ w : V3,
          e i * e j * ((w i - meanVelocity h i) * (w j - meanVelocity h j) * h w) =
        ∫ w : V3, ∑ j : Fin 3,
          e i * e j * ((w i - meanVelocity h i) * (w j - meanVelocity h j) * h w) :=
    fun i => (integral_finsetSum _ fun j _ => (hint i j).const_mul (e i * e j)).symm
  simp_rw [hsum_j]
  rw [← integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hint i j).const_mul (e i * e j)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [inner_eq_sum, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change e i * e j * ((w i - meanVelocity h i) * (w j - meanVelocity h j) * h w) =
    (w i - meanVelocity h i) * e i * ((w j - meanVelocity h j) * e j) * h w
  ring

theorem covMatrix_eigenvalue_ge {f : V3 → ℝ} {α : ℝ} (hα : α ≤ 0)
    (hf0 : ∀ w, 0 ≤ f w)
    (hf : Integrable f) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * f w)
    (hH : Integrable fun w : V3 => f w * Real.log (f w))
    {M₀ M₁ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (_hM₁ : 0 < M₁) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hM_hi : mass f ≤ M₁) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    (hm_pos : 0 < mass (fun w : V3 => (1 + ‖w‖ ^ 2) ^ α * f w))
    (k : Fin 3) :
    covEigLower M₀ M₁ E₀ H₀ α ≤
      (covMatrix_isHermitian (fun w : V3 => (1 + ‖w‖ ^ 2) ^ α * f w)).eigenvalues k := by
  let h : V3 → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ α * f w
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg (Real.rpow_nonneg (by positivity) α) (hf0 w)
  have hh_le : ∀ w, h w ≤ f w := fun w => by
    have : (1 + ‖w‖ ^ 2) ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [sq_nonneg ‖w‖]) hα
    exact mul_le_of_le_one_left (hf0 w) this
  have hh_int : Integrable h := hf.mono'
    (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun w => Or.inl (by linarith [sq_nonneg ‖w‖] : 1 + ‖w‖ ^ 2 ≠ 0)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hh0 w)]; exact hh_le w)
  have hhE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w := hE.mono'
    (continuous_norm.pow 2 |>.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh0 w))]
      exact mul_le_mul_of_nonneg_left (hh_le w) (sq_nonneg _))
  have hm_hi : mass h ≤ M₁ :=
    (integral_mono hh_int hf hh_le).trans hM_hi
  let hHmat := covMatrix_isHermitian h
  let e : V3 := hHmat.eigenvectorBasis k
  have he_norm : ‖e‖ = 1 := hHmat.eigenvectorBasis.orthonormal.1 k
  have heig : hHmat.eigenvalues k = star e.ofLp ⬝ᵥ (covMatrix h *ᵥ e.ofLp) := by
    have hmul := hHmat.mulVec_eigenvectorBasis k
    have hdot := congrArg (fun x => star e.ofLp ⬝ᵥ x) hmul
    rw [show e.ofLp = (hHmat.eigenvectorBasis k).ofLp from rfl] at hdot ⊢
    rw [hdot, dotProduct_smul, smul_eq_mul]
    have hunit : star (hHmat.eigenvectorBasis k).ofLp ⬝ᵥ (hHmat.eigenvectorBasis k).ofLp = 1 := by
      have := EuclideanSpace.inner_eq_star_dotProduct (hHmat.eigenvectorBasis k)
        (hHmat.eigenvectorBasis k)
      rw [real_inner_self_eq_norm_sq, he_norm, one_pow] at this
      exact this.symm
    rw [hunit, mul_one]
  rw [heig, covMatrix_quad_eq hh0 hh_int hhE e]
  set R := nonconcRadius E₀ (M₀ / 2)
  set δ := covSlabDelta M₀ E₀ H₀
  have hR1 : 1 ≤ R := one_le_nonconcRadius E₀ (M₀ / 2)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hδpos : 0 < δ := covSlabDelta_pos hM₀
  let slab : Set V3 := {w ∈ ball (0 : V3) R | |⟪w - meanVelocity h, e⟫| < δ}
  have hslab_m : MeasurableSet slab := by
    have hcont : Continuous fun w : V3 => |⟪w - meanVelocity h, e⟫| :=
      ((continuous_id.sub continuous_const).inner continuous_const).abs
    exact measurableSet_ball.inter (isOpen_lt hcont continuous_const).measurableSet
  have hslab_vol : volume slab ≤ ENNReal.ofReal (nonconcDelta E₀ H₀ (M₀ / 2)) := by
    have h := volume_slab_inter_ball_le hRpos hδpos (meanVelocity h) he_norm
    have heq : 8 * R ^ 2 * δ = nonconcDelta E₀ H₀ (M₀ / 2) := by
      change 8 * R ^ 2 * (nonconcDelta E₀ H₀ (M₀ / 2) / (8 * R ^ 2)) = _
      field_simp
    rwa [heq] at h
  have hmass_l := nonconcentration_ball_diff_lintegral hf0 hf hE hH hE₀ (half_pos hM₀)
    hM_le hE_le hH_le hslab_m hslab_vol
  rw [show M₀ - M₀ / 2 = M₀ / 2 by ring] at hmass_l
  have hinner_int : Integrable fun w : V3 => ⟪w - meanVelocity h, e⟫ ^ 2 * h w := by
    refine ((hh_int.add hhE).const_mul (2 + 2 * ‖meanVelocity h‖ ^ 2)).mono'
      (((by fun_prop : Continuous fun w : V3 => ⟪w - meanVelocity h, e⟫ ^ 2).aestronglyMeasurable).mul
        hh_int.aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh0 w))]
    have hcs : ⟪w - meanVelocity h, e⟫ ^ 2 ≤ ‖w - meanVelocity h‖ ^ 2 := by
      have := abs_real_inner_le_norm (w - meanVelocity h) e
      rw [he_norm, mul_one] at this
      rw [← sq_abs ⟪w - meanVelocity h, e⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have htr : ‖w - meanVelocity h‖ ^ 2 ≤ (2 + 2 * ‖meanVelocity h‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
      have := norm_sub_le w (meanVelocity h)
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖w‖ - ‖meanVelocity h‖), sq_nonneg ‖w‖, sq_nonneg ‖meanVelocity h‖]
    simp only [Pi.add_apply]
    calc ⟪w - meanVelocity h, e⟫ ^ 2 * h w
        ≤ (2 + 2 * ‖meanVelocity h‖ ^ 2) * (1 + ‖w‖ ^ 2) * h w :=
          mul_le_mul_of_nonneg_right (hcs.trans htr) (hh0 w)
      _ = (2 + 2 * ‖meanVelocity h‖ ^ 2) * (h w + ‖w‖ ^ 2 * h w) := by ring
  have hlb_l : ENNReal.ofReal ((1 + R ^ 2) ^ α * δ ^ 2 * (M₀ / 2)) ≤
      ∫⁻ w : V3, ENNReal.ofReal (⟪w - meanVelocity h, e⟫ ^ 2 * h w) := by
    calc ENNReal.ofReal ((1 + R ^ 2) ^ α * δ ^ 2 * (M₀ / 2))
        = ENNReal.ofReal ((1 + R ^ 2) ^ α * δ ^ 2) * ENNReal.ofReal (M₀ / 2) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((1 + R ^ 2) ^ α * δ ^ 2) *
            ∫⁻ w in ball (0 : V3) R \ slab, ENNReal.ofReal (f w) := by gcongr
      _ = ∫⁻ w in ball (0 : V3) R \ slab,
            ENNReal.ofReal ((1 + R ^ 2) ^ α * δ ^ 2 * f w) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ∫⁻ w in ball (0 : V3) R \ slab, ENNReal.ofReal (⟪w - meanVelocity h, e⟫ ^ 2 * h w) := by
          refine setLIntegral_mono' (measurableSet_ball.diff hslab_m) fun w ⟨hwR, hwnotslab⟩ => ?_
          apply ENNReal.ofReal_le_ofReal
          have hge : δ ≤ |⟪w - meanVelocity h, e⟫| := by
            by_contra hlt; push Not at hlt; exact hwnotslab ⟨hwR, hlt⟩
          have hsq : δ ^ 2 ≤ ⟪w - meanVelocity h, e⟫ ^ 2 := by
            rw [← sq_abs ⟪w - meanVelocity h, e⟫]
            exact pow_le_pow_left₀ hδpos.le hge 2
          have hwlt : ‖w‖ < R := mem_ball_zero_iff.1 hwR
          have hpow : (1 + R ^ 2) ^ α ≤ (1 + ‖w‖ ^ 2) ^ α :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (by linarith [pow_le_pow_left₀ (norm_nonneg w) hwlt.le 2]) hα
          change (1 + R ^ 2) ^ α * δ ^ 2 * f w ≤
            ⟪w - meanVelocity h, e⟫ ^ 2 * ((1 + ‖w‖ ^ 2) ^ α * f w)
          calc (1 + R ^ 2) ^ α * δ ^ 2 * f w
              = δ ^ 2 * ((1 + R ^ 2) ^ α * f w) := by ring
            _ ≤ ⟪w - meanVelocity h, e⟫ ^ 2 * ((1 + ‖w‖ ^ 2) ^ α * f w) :=
                mul_le_mul hsq (mul_le_mul_of_nonneg_right hpow (hf0 w))
                  (mul_nonneg (Real.rpow_nonneg (by positivity) α) (hf0 w)) (sq_nonneg _)
      _ ≤ ∫⁻ w : V3, ENNReal.ofReal (⟪w - meanVelocity h, e⟫ ^ 2 * h w) :=
          setLIntegral_le_lintegral _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hinner_int
    (ae_of_all _ fun w => mul_nonneg (sq_nonneg _) (hh0 w))] at hlb_l
  have hlb := (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun w => mul_nonneg (sq_nonneg _) (hh0 w))).1 hlb_l
  have hinv : M₁⁻¹ ≤ (mass h)⁻¹ := inv_anti₀ hm_pos hm_hi
  calc covEigLower M₀ M₁ E₀ H₀ α
      = M₁⁻¹ * ((1 + R ^ 2) ^ α * δ ^ 2 * (M₀ / 2)) := by simp [covEigLower]; ring
    _ ≤ (mass h)⁻¹ * ∫ w : V3, ⟪w - meanVelocity h, e⟫ ^ 2 * h w :=
        mul_le_mul hinv hlb (by positivity) (by positivity)

/-- Rotating a weight density `h` by `O : V3 ≃ₗᵢ[ℝ] V3` transforms its covariance matrix by
conjugation and diagonalizes it when `O` is formed from an orthonormal eigenbasis. -/
theorem covMatrix_comp_eigenvectorBasis (h : V3 → ℝ) (hh0 : ∀ w, 0 ≤ h w)
    (hh : Integrable h) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w) (hm : 0 < mass h)
    (i j : Fin 3) (hij : i ≠ j) :
    let hH := covMatrix_isHermitian h
    let O : V3 ≃ₗᵢ[ℝ] V3 := hH.eigenvectorBasis.repr.symm
    let h' : V3 → ℝ := fun w => h (O w)
    ∫ w : V3, (w i - meanVelocity h' i) * (w j - meanVelocity h' j) * h' w = 0 := by
  intro hH O h'
  let eO : V3 ≃ᵐ V3 := O.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eO volume volume := O.measurePreserving
  have hmass : mass h' = mass h := hmp.integral_comp' (g := h)
  have hmean : meanVelocity h' = O.symm (meanVelocity h) := by
    unfold meanVelocity
    rw [hmass]
    have hsm : ∫ w : V3, h (O w) • w = O.symm (∫ w : V3, h w • w) := by
      have hcomm := O.symm.toContinuousLinearMap.integral_comp_comm
        (integrable_smul_id_mul hh0 hh hE)
      have hcomm' : ∫ w : V3, O.symm (h w • w) = O.symm (∫ w : V3, h w • w) := hcomm
      rw [← hcomm']
      have := hmp.integral_comp' (g := fun w : V3 => O.symm (h w • w))
      simpa [eO, O.symm.map_smul, O.symm_apply_apply] using this
    rw [hsm, O.symm.map_smul]
  have hcoord : ∀ (w : V3) (k : Fin 3), (O.symm w) k = ⟪w, hH.eigenvectorBasis k⟫ := by
    intro w k
    change (hH.eigenvectorBasis.repr w) k = _
    rw [hH.eigenvectorBasis.repr_apply_apply, real_inner_comm]
  have hch : ∫ w : V3, (w i - meanVelocity h' i) * (w j - meanVelocity h' j) * h' w =
      ∫ w : V3, ⟪w - meanVelocity h, hH.eigenvectorBasis i⟫ *
        ⟪w - meanVelocity h, hH.eigenvectorBasis j⟫ * h w := by
    rw [← hmp.integral_comp' (g := fun w : V3 => ⟪w - meanVelocity h, hH.eigenvectorBasis i⟫ *
      ⟪w - meanVelocity h, hH.eigenvectorBasis j⟫ * h w)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hsub : w - meanVelocity h' = O.symm (O w - meanVelocity h) := by
      rw [hmean, O.symm.map_sub, O.symm_apply_apply]
    have hew : eO w = O w := rfl
    simp only [h', hew]
    rw [← hcoord (O w - meanVelocity h) i, ← hcoord (O w - meanVelocity h) j, ← hsub,
      PiLp.sub_apply, PiLp.sub_apply]
  rw [hch]
  have hzero : star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
      (covMatrix h *ᵥ (hH.eigenvectorBasis j).ofLp) = 0 := by
    rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul]
    have horth : star (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = 0 := by
      have := EuclideanSpace.inner_eq_star_dotProduct (hH.eigenvectorBasis j)
        (hH.eigenvectorBasis i)
      rw [hH.eigenvectorBasis.orthonormal.2 hij.symm] at this
      exact this.symm
    rw [horth, mul_zero]
  have hint := fun a b => integrable_centered_prod hh0 hh hE (meanVelocity h) a b
  have hbil : star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
      (covMatrix h *ᵥ (hH.eigenvectorBasis j).ofLp) =
      (mass h)⁻¹ * ∫ w : V3, ⟪w - meanVelocity h, hH.eigenvectorBasis i⟫ *
        ⟪w - meanVelocity h, hH.eigenvectorBasis j⟫ * h w := by
    set ei := hH.eigenvectorBasis i
    set ej := hH.eigenvectorBasis j
    have hlhs : star ei.ofLp ⬝ᵥ (covMatrix h *ᵥ ej.ofLp) =
        (mass h)⁻¹ * ∑ a : Fin 3, ∑ b : Fin 3,
          ei a * ej b * ∫ w : V3, (w a - meanVelocity h a) * (w b - meanVelocity h b) * h w := by
      simp only [dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hlhs]
    congr 1
    simp_rw [← integral_const_mul]
    have hsum_b : ∀ a : Fin 3,
        ∑ b : Fin 3, ∫ w : V3,
            ei a * ej b * ((w a - meanVelocity h a) * (w b - meanVelocity h b) * h w) =
          ∫ w : V3, ∑ b : Fin 3,
            ei a * ej b * ((w a - meanVelocity h a) * (w b - meanVelocity h b) * h w) :=
      fun a => (integral_finsetSum _ fun b _ => (hint a b).const_mul (ei a * ej b)).symm
    simp_rw [hsum_b]
    rw [← integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hint a b).const_mul (ei a * ej b)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change ei a * ej b * ((w a - meanVelocity h a) * (w b - meanVelocity h b) * h w) =
      (w a - meanVelocity h a) * ei a * ((w b - meanVelocity h b) * ej b) * h w
    ring
  rw [hbil, mul_eq_zero, or_iff_right (inv_ne_zero hm.ne')] at hzero
  exact hzero

theorem covMatrix_diag_comp_eigenvectorBasis (h : V3 → ℝ) (hh0 : ∀ w, 0 ≤ h w)
    (hh : Integrable h) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w) (hm : 0 < mass h)
    (k : Fin 3) :
    let hH := covMatrix_isHermitian h
    let O : V3 ≃ₗᵢ[ℝ] V3 := hH.eigenvectorBasis.repr.symm
    let h' : V3 → ℝ := fun w => h (O w)
    ∫ w : V3, (w k - meanVelocity h' k) ^ 2 * h' w = mass h * hH.eigenvalues k := by
  intro hH O h'
  let eO : V3 ≃ᵐ V3 := O.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eO volume volume := O.measurePreserving
  have hmass : mass h' = mass h := hmp.integral_comp' (g := h)
  have hmean : meanVelocity h' = O.symm (meanVelocity h) := by
    unfold meanVelocity
    rw [hmass]
    have hsm : ∫ w : V3, h (O w) • w = O.symm (∫ w : V3, h w • w) := by
      have hcomm := O.symm.toContinuousLinearMap.integral_comp_comm
        (integrable_smul_id_mul hh0 hh hE)
      have hcomm' : ∫ w : V3, O.symm (h w • w) = O.symm (∫ w : V3, h w • w) := hcomm
      rw [← hcomm']
      have := hmp.integral_comp' (g := fun w : V3 => O.symm (h w • w))
      simpa [eO, O.symm.map_smul, O.symm_apply_apply] using this
    rw [hsm, O.symm.map_smul]
  have hcoord : ∀ (w : V3), (O.symm w) k = ⟪w, hH.eigenvectorBasis k⟫ := fun w => by
    change (hH.eigenvectorBasis.repr w) k = _
    rw [hH.eigenvectorBasis.repr_apply_apply, real_inner_comm]
  have hch : ∫ w : V3, (w k - meanVelocity h' k) ^ 2 * h' w =
      ∫ w : V3, ⟪w - meanVelocity h, hH.eigenvectorBasis k⟫ ^ 2 * h w := by
    rw [← hmp.integral_comp' (g := fun w : V3 => ⟪w - meanVelocity h, hH.eigenvectorBasis k⟫ ^ 2 * h w)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hsub : w - meanVelocity h' = O.symm (O w - meanVelocity h) := by
      rw [hmean, O.symm.map_sub, O.symm_apply_apply]
    have hew : eO w = O w := rfl
    simp only [h', hew]
    rw [← hcoord (O w - meanVelocity h), ← hsub, PiLp.sub_apply]
  rw [hch]
  have heig : hH.eigenvalues k =
      star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (covMatrix h *ᵥ (hH.eigenvectorBasis k).ofLp) := by
    rw [hH.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
    have hunit : star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp = 1 := by
      have := EuclideanSpace.inner_eq_star_dotProduct (hH.eigenvectorBasis k)
        (hH.eigenvectorBasis k)
      rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 k, one_pow] at this
      exact this.symm
    rw [hunit, mul_one]
  rw [heig, covMatrix_quad_eq hh0 hh hE, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

/-! ### Helper: weighted `H¹` coercivity via Cauchy–Schwarz (used for both soft/Coulomb and Maxwell) -/

private lemma weighted_ibp_mul_grad_log {f ω η : V3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hpos : ∀ v, 0 < f v) (hω0 : ∀ v, 0 < ω v) (hη0 : ∀ w, 0 < η w)
    (hη_c1 : ContDiff ℝ 1 η) (hf_int : Integrable f)
    (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hI : Integrable fun v : V3 => ω v * (‖gradient f v‖ ^ 2 / f v))
    (hη_le_one : ∀ w, η w ≤ 1)
    {Cη : ℝ} (hCη : ∀ w : V3, (1 + ‖w‖ ^ 2) ^ 2 * η w ^ 2 ≤ Cη * (1 + ‖w‖ ^ 2) * ω w)
    {Gη : ℝ} (hGη : ∀ (w : V3) (k : Fin 3), |fderiv ℝ η w (EuclideanSpace.single k 1)| ≤ Gη)
    (φ : V3 → ℝ) (hφ : ContDiff ℝ 1 φ)
    {Cφ : ℝ} (hCφ0 : 0 ≤ Cφ) (hCφ : ∀ w : V3, |φ w| ≤ Cφ * (1 + ‖w‖ ^ 2))
    (k : Fin 3) {Kφ : ℝ} (hKφ0 : 0 ≤ Kφ)
    (hKφ : ∀ w : V3, |fderiv ℝ φ w (EuclideanSpace.single k 1)| ≤ Kφ * (1 + ‖w‖ ^ 2)) :
    ∫ w : V3, φ w * η w * (f w * gradient (fun v => Real.log (f v)) w k) =
      -∫ w : V3, (fderiv ℝ φ w (EuclideanSpace.single k 1) * η w +
        φ w * fderiv ℝ η w (EuclideanSpace.single k 1)) * f w := by
  have hh0 : ∀ w, 0 ≤ η w * f w := fun w => mul_nonneg (hη0 w).le (hpos w).le
  have hh_int : Integrable fun w => η w * f w := hf_int.mono'
    (hη_c1.continuous.aestronglyMeasurable.mul hf.continuous.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hh0 w)]; exact mul_le_of_le_one_left (hpos w).le (hη_le_one w))
  have hhE : Integrable fun w : V3 => ‖w‖ ^ 2 * (η w * f w) := hE.mono'
    (continuous_norm.pow 2 |>.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh0 w))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hpos w).le (hη_le_one w)) (sq_nonneg _))
  have hfd_f : ∀ w l, fderiv ℝ f w (EuclideanSpace.single l 1) =
      f w * gradient (fun v => Real.log (f v)) w l := fun w l => by
    rw [partial_eq_gradient_coord (hf.differentiable one_ne_zero) l w,
      gradient_log_eq (hf.differentiable one_ne_zero w) (hpos w).ne',
      PiLp.smul_apply, smul_eq_mul]
    have hne : f w ≠ 0 := (hpos w).ne'
    field_simp
  have hprod_int : Integrable fun w : V3 => (φ w * η w) * f w := by
    refine ((hh_int.add hhE).const_mul Cφ).mono'
      (((hφ.continuous.mul hη_c1.continuous).mul hf.continuous).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hη0 w), abs_of_pos (hpos w)]
    simp only [Pi.add_apply]
    calc |φ w| * η w * f w ≤ Cφ * (1 + ‖w‖ ^ 2) * (η w * f w) := by
          have := hCφ w; nlinarith [mul_pos (hη0 w) (hpos w)]
      _ = Cφ * (η w * f w + ‖w‖ ^ 2 * (η w * f w)) := by ring
  have hdf_int : Integrable fun w : V3 => (φ w * η w) * fderiv ℝ f w (EuclideanSpace.single k 1) := by
    have hdom := ((hf_int.add hE).const_mul (Cφ ^ 2 * Cη)).add hI
    refine hdom.mono'
      (((hφ.continuous.mul hη_c1.continuous).mul
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hη0 w),
      partial_eq_gradient_coord (hf.differentiable one_ne_zero) k w]
    have hgrad_le : |gradient f w k| ≤ ‖gradient f w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f w) k
    have hsq : |φ w| * η w * |gradient f w k| ≤
        (|φ w| ^ 2 * η w ^ 2 / ω w) * f w + ω w * (‖gradient f w‖ ^ 2 / f w) := by
      set a := (|φ w| * η w / Real.sqrt (ω w)) * Real.sqrt (f w)
      set b := (Real.sqrt (ω w) / Real.sqrt (f w)) * |gradient f w k|
      have hab : a * b = |φ w| * η w * |gradient f w k| := by
        simp only [a, b]
        have h1 : Real.sqrt (ω w) ≠ 0 := (Real.sqrt_pos.2 (hω0 w)).ne'
        have h2 : Real.sqrt (f w) ≠ 0 := (Real.sqrt_pos.2 (hpos w)).ne'
        field_simp
      have ham : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have ha2 : a ^ 2 = (|φ w| ^ 2 * η w ^ 2 / ω w) * f w := by
        simp only [a, mul_pow, div_pow, Real.sq_sqrt (hω0 w).le, Real.sq_sqrt (hpos w).le]
      have hb2 : b ^ 2 ≤ ω w * (‖gradient f w‖ ^ 2 / f w) := by
        simp only [b, mul_pow, div_pow, Real.sq_sqrt (hω0 w).le, Real.sq_sqrt (hpos w).le]
        have hgk : |gradient f w k| ^ 2 ≤ ‖gradient f w‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hgrad_le 2
        calc ω w / f w * |gradient f w k| ^ 2 ≤ ω w / f w * ‖gradient f w‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hgk (div_nonneg (hω0 w).le (hpos w).le)
          _ = ω w * (‖gradient f w‖ ^ 2 / f w) := by ring
      linarith
    have hcoef : |φ w| ^ 2 * η w ^ 2 / ω w ≤ Cφ ^ 2 * Cη * (1 + ‖w‖ ^ 2) := by
      rw [div_le_iff₀ (hω0 w)]
      have h1 : |φ w| ^ 2 ≤ Cφ ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 := by
        calc |φ w| ^ 2 ≤ (Cφ * (1 + ‖w‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hCφ w) 2
          _ = Cφ ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 := mul_pow _ _ 2
      calc |φ w| ^ 2 * η w ^ 2 ≤ Cφ ^ 2 * ((1 + ‖w‖ ^ 2) ^ 2 * η w ^ 2) := by nlinarith [sq_nonneg (η w)]
        _ ≤ Cφ ^ 2 * (Cη * (1 + ‖w‖ ^ 2) * ω w) := mul_le_mul_of_nonneg_left (hCη w) (sq_nonneg Cφ)
        _ = Cφ ^ 2 * Cη * (1 + ‖w‖ ^ 2) * ω w := by ring
    simp only [Pi.add_apply]
    have := mul_le_mul_of_nonneg_right hcoef (hpos w).le
    linarith
  have hfd_phi_eta : ∀ w, fderiv ℝ (fun z => φ z * η z) w (EuclideanSpace.single k 1) =
      fderiv ℝ φ w (EuclideanSpace.single k 1) * η w +
      φ w * fderiv ℝ η w (EuclideanSpace.single k 1) := fun w => by
    have hd := ((hφ.differentiable one_ne_zero w).hasFDerivAt.mul
      (hη_c1.differentiable one_ne_zero w).hasFDerivAt).fderiv
    change fderiv ℝ (φ * η) w (EuclideanSpace.single k 1) = _
    rw [hd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have h2_int : Integrable fun w : V3 =>
      fderiv ℝ (fun z => φ z * η z) w (EuclideanSpace.single k 1) * f w := by
    refine ((hf_int.add hE).const_mul (Kφ + Cφ * Gη)).mono'
      ((((hφ.mul hη_c1).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hf.continuous).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos w), hfd_phi_eta]
    have htri : |fderiv ℝ φ w (EuclideanSpace.single k 1) * η w +
        φ w * fderiv ℝ η w (EuclideanSpace.single k 1)| ≤
        (Kφ + Cφ * Gη) * (1 + ‖w‖ ^ 2) := by
      calc _ ≤ |fderiv ℝ φ w (EuclideanSpace.single k 1)| * η w +
            |φ w| * |fderiv ℝ η w (EuclideanSpace.single k 1)| := by
            simpa [abs_mul, abs_of_pos (hη0 w)] using abs_add_le
              (fderiv ℝ φ w (EuclideanSpace.single k 1) * η w)
              (φ w * fderiv ℝ η w (EuclideanSpace.single k 1))
        _ ≤ Kφ * (1 + ‖w‖ ^ 2) * 1 + Cφ * (1 + ‖w‖ ^ 2) * Gη :=
            add_le_add
              (mul_le_mul (hKφ w) (hη_le_one w) (hη0 w).le (by positivity))
              (mul_le_mul (hCφ w) (hGη w k) (abs_nonneg _) (by positivity))
        _ = (Kφ + Cφ * Gη) * (1 + ‖w‖ ^ 2) := by ring
    simp only [Pi.add_apply]
    nlinarith [hpos w]
  have hibp := integral_mul_partial_eq_neg (hφ.mul hη_c1) hf k hprod_int hdf_int h2_int
  simp_rw [hfd_f, hfd_phi_eta] at hibp
  exact hibp

private lemma weighted_cross_term_ibp {f ω η : V3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hpos : ∀ v, 0 < f v) (hω0 : ∀ v, 0 < ω v) (hη0 : ∀ w, 0 < η w)
    (hη_c1 : ContDiff ℝ 1 η) (hf_int : Integrable f)
    (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hI : Integrable fun v : V3 => ω v * (‖gradient f v‖ ^ 2 / f v))
    (i j : Fin 3) (hij : i ≠ j)
    (hcov_off : ∫ w : V3, (w i - meanVelocity (fun w => η w * f w) i) *
      (w j - meanVelocity (fun w => η w * f w) j) * (η w * f w) = 0)
    (hη_le_one : ∀ w, η w ≤ 1)
    {Cη : ℝ} (hCη : ∀ w : V3, (1 + ‖w‖ ^ 2) ^ 2 * η w ^ 2 ≤ Cη * (1 + ‖w‖ ^ 2) * ω w)
    {Gη : ℝ} (hGη0 : 0 ≤ Gη)
    (hGη : ∀ (w : V3) (k : Fin 3), |fderiv ℝ η w (EuclideanSpace.single k 1)| ≤ Gη)
    (hmean_zero : ∀ k : Fin 3, ∫ w : V3, (w k - meanVelocity (fun w => η w * f w) k) * (η w * f w) = 0)
    (v : V3) :
    let h : V3 → ℝ := fun w => η w * f w
    let u : V3 := meanVelocity h
    let S : ℝ := ∫ w : V3, (w i - u i) ^ 2 * h w
    let g : V3 → V3 := gradient (fun v => Real.log (f v))
    let Rfun : V3 → ℝ := fun v =>
      (v i - u i) * (∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1) * f w) -
      (∫ w : V3, (w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f w) -
      mass h * (v j - u j) -
      (v j - u j) * (∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w) +
      (∫ w : V3, (w j - u j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w)
    ∫ w : V3, h w * (w i - u i) * crossComp (v - w) (g v - g w) i j =
      -S * g v j + Rfun v := by
  intro h u S g Rfun
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg (hη0 w).le (hpos w).le
  have hh_int : Integrable h := hf_int.mono'
    (hη_c1.continuous.aestronglyMeasurable.mul hf.continuous.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hh0 w)]; exact mul_le_of_le_one_left (hpos w).le (hη_le_one w))
  have hhE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w := hE.mono'
    (continuous_norm.pow 2 |>.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh0 w))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hpos w).le (hη_le_one w)) (sq_nonneg _))
  have hIb_int : ∀ (φ : V3 → ℝ), ContDiff ℝ 1 φ →
      (∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ w : V3, |φ w| ≤ Cφ * (1 + ‖w‖ ^ 2)) →
      (∃ Dφ : ℝ, 0 ≤ Dφ ∧ ∀ w : V3, |fderiv ℝ φ w (EuclideanSpace.single j 1)| ≤ Dφ * (1 + ‖w‖ ^ 2)) →
      (∃ Eφ : ℝ, 0 ≤ Eφ ∧ ∀ w : V3, |fderiv ℝ φ w (EuclideanSpace.single i 1)| ≤ Eφ * (1 + ‖w‖ ^ 2)) →
      ∀ k : Fin 3, (k = i ∨ k = j) →
      ∫ w : V3, φ w * η w * (f w * g w k) =
        -∫ w : V3, (fderiv ℝ φ w (EuclideanSpace.single k 1) * η w +
          φ w * fderiv ℝ η w (EuclideanSpace.single k 1)) * f w := by
    intro φ hφ ⟨Cφ, hCφ0, hCφ⟩ ⟨Dφ, hDφ0, hDφ⟩ ⟨Eφ, hEφ0, hEφ⟩ k hk
    rcases hk with rfl | rfl
    · exact weighted_ibp_mul_grad_log hf hpos hω0 hη0 hη_c1 hf_int hE hI hη_le_one hCη hGη
        φ hφ hCφ0 hCφ k hEφ0 hEφ
    · exact weighted_ibp_mul_grad_log hf hpos hω0 hη0 hη_c1 hf_int hE hI hη_le_one hCη hGη
        φ hφ hCφ0 hCφ k hDφ0 hDφ
  suffices ∫ w : V3, h w * (w i - u i) * crossComp (v - w) (g v - g w) i j =
      -S * g v j + Rfun v from this
  · have hq_exp : ∀ w : V3, h w * (w i - u i) * crossComp (v - w) (g v - g w) i j =
        ((v i - u i) * ((w i - u i) * h w) - (w i - u i) ^ 2 * h w) * g v j -
        ((v j - u j) * ((w i - u i) * h w) - (w i - u i) * (w j - u j) * h w) * g v i -
        ((v i - w i) * (w i - u i)) * η w * (f w * g w j) +
        ((v j - w j) * (w i - u i)) * η w * (f w * g w i) := by
      intro w
      simp only [crossComp, PiLp.sub_apply, h]
      ring
    -- Integrability of each piece
    have hi_lin : Integrable fun w : V3 => (w i - u i) * h w := by
      have hc := integrable_coord_mul hh0 hh_int hhE i
      exact (hc.sub (hh_int.const_mul (u i))).congr (ae_of_all _ fun w => by simp only [Pi.sub_apply]; ring)
    have hi_sq : Integrable fun w : V3 => (w i - u i) ^ 2 * h w := by
      simpa [sq] using integrable_centered_prod hh0 hh_int hhE u i i
    have hi_off : Integrable fun w : V3 => (w i - u i) * (w j - u j) * h w :=
      integrable_centered_prod hh0 hh_int hhE u i j
    have hi_t1 : Integrable fun w : V3 =>
        ((v i - u i) * ((w i - u i) * h w) - (w i - u i) ^ 2 * h w) * g v j :=
      ((hi_lin.const_mul (v i - u i)).sub hi_sq).mul_const (g v j)
    have hi_t2 : Integrable fun w : V3 =>
        ((v j - u j) * ((w i - u i) * h w) - (w i - u i) * (w j - u j) * h w) * g v i :=
      ((hi_lin.const_mul (v j - u j)).sub hi_off).mul_const (g v i)
    have hi_t34 : ∀ (a b k : Fin 3) (ha : a = i ∨ a = j),
        Integrable fun w : V3 => ((v a - w a) * (w i - u i)) * η w * (f w * g w k) := by
      intro a b k _
      set Cφ : ℝ := 2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2
      have hdom := ((hf_int.add hE).const_mul (Cφ ^ 2 * Cη)).add hI
      have hmeas : AEStronglyMeasurable
          (fun w : V3 => ((v a - w a) * (w i - u i)) * η w * (f w * g w k)) volume := by
        have h1 : Continuous fun w : V3 => ((v a - w a) * (w i - u i)) * η w := by
          have := hη_c1.continuous; fun_prop
        have h2 : Continuous fun w : V3 => f w * g w k := by
          have hlog := continuous_gradient_log hf hpos
          exact hf.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hlog)
        exact (h1.mul h2).aestronglyMeasurable
      refine hdom.mono' hmeas (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hη0 w),
        abs_mul (f w) (g w k), abs_of_pos (hpos w)]
      have hφ_le : |(v a - w a) * (w i - u i)| ≤ Cφ * (1 + ‖w‖ ^ 2) := by
        rw [abs_mul]
        have ha1 : |v a - w a| ≤ ‖v‖ + ‖w‖ :=
          (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w a))
        have hi1 : |w i - u i| ≤ ‖w‖ + ‖u‖ :=
          (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i))
        have : (‖v‖ + ‖w‖) * (‖w‖ + ‖u‖) ≤ Cφ * (1 + ‖w‖ ^ 2) := by
          simp only [Cφ]
          nlinarith [sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖), sq_nonneg (‖v‖ - ‖u‖),
            sq_nonneg (‖v‖ * ‖w‖), sq_nonneg (‖u‖ * ‖w‖),
            sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖u‖]
        exact (mul_le_mul ha1 hi1 (abs_nonneg _) (by positivity)).trans this
      have hg_eq : f w * |g w k| = |gradient f w k| := by
        rw [show g w k = gradient f w k / f w by
          simp [g, gradient_log_eq (hf.differentiable one_ne_zero w) (hpos w).ne',
            div_eq_inv_mul], abs_div, abs_of_pos (hpos w)]
        have hne : f w ≠ 0 := (hpos w).ne'
        field_simp
      have hgrad_le : |gradient f w k| ≤ ‖gradient f w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f w) k
      have hsq : |(v a - w a) * (w i - u i)| * η w * (f w * |g w k|) ≤
          (|(v a - w a) * (w i - u i)| ^ 2 * η w ^ 2 / ω w) * f w +
            ω w * (‖gradient f w‖ ^ 2 / f w) := by
        rw [hg_eq]
        set α := (|(v a - w a) * (w i - u i)| * η w / Real.sqrt (ω w)) * Real.sqrt (f w)
        set β := (Real.sqrt (ω w) / Real.sqrt (f w)) * |gradient f w k|
        have hab : α * β = |(v a - w a) * (w i - u i)| * η w * |gradient f w k| := by
          simp only [α, β]
          have h1 : Real.sqrt (ω w) ≠ 0 := (Real.sqrt_pos.2 (hω0 w)).ne'
          have h2 : Real.sqrt (f w) ≠ 0 := (Real.sqrt_pos.2 (hpos w)).ne'
          field_simp
        have ham : α * β ≤ α ^ 2 + β ^ 2 := by nlinarith [sq_nonneg (α - β)]
        have ha2 : α ^ 2 = (|(v a - w a) * (w i - u i)| ^ 2 * η w ^ 2 / ω w) * f w := by
          simp only [α, mul_pow, div_pow, Real.sq_sqrt (hω0 w).le, Real.sq_sqrt (hpos w).le]
        have hb2 : β ^ 2 ≤ ω w * (‖gradient f w‖ ^ 2 / f w) := by
          simp only [β, mul_pow, div_pow, Real.sq_sqrt (hω0 w).le, Real.sq_sqrt (hpos w).le]
          have hgk : |gradient f w k| ^ 2 ≤ ‖gradient f w‖ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hgrad_le 2
          calc ω w / f w * |gradient f w k| ^ 2 ≤ ω w / f w * ‖gradient f w‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hgk (div_nonneg (hω0 w).le (hpos w).le)
            _ = ω w * (‖gradient f w‖ ^ 2 / f w) := by ring
        linarith
      have hcoef : |(v a - w a) * (w i - u i)| ^ 2 * η w ^ 2 / ω w ≤
          Cφ ^ 2 * Cη * (1 + ‖w‖ ^ 2) := by
        rw [div_le_iff₀ (hω0 w)]
        have h1 : |(v a - w a) * (w i - u i)| ^ 2 ≤ Cφ ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 := by
          calc _ ≤ (Cφ * (1 + ‖w‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hφ_le 2
            _ = _ := mul_pow _ _ 2
        calc _ ≤ Cφ ^ 2 * ((1 + ‖w‖ ^ 2) ^ 2 * η w ^ 2) := by nlinarith [sq_nonneg (η w)]
          _ ≤ Cφ ^ 2 * (Cη * (1 + ‖w‖ ^ 2) * ω w) := mul_le_mul_of_nonneg_left (hCη w) (sq_nonneg Cφ)
          _ = Cφ ^ 2 * Cη * (1 + ‖w‖ ^ 2) * ω w := by ring
      simp only [Pi.add_apply]
      have := mul_le_mul_of_nonneg_right hcoef (hpos w).le
      linarith
    have hi3 := hi_t34 i i j (Or.inl rfl)
    have hi4 := hi_t34 j j i (Or.inr rfl)
    have hsplit : ∫ w : V3, h w * (w i - u i) * crossComp (v - w) (g v - g w) i j =
        (∫ w : V3, ((v i - u i) * ((w i - u i) * h w) - (w i - u i) ^ 2 * h w) * g v j) -
        (∫ w : V3, ((v j - u j) * ((w i - u i) * h w) - (w i - u i) * (w j - u j) * h w) * g v i) -
        (∫ w : V3, ((v i - w i) * (w i - u i)) * η w * (f w * g w j)) +
        (∫ w : V3, ((v j - w j) * (w i - u i)) * η w * (f w * g w i)) := by
      simp_rw [hq_exp]
      rw [integral_add
          (f := fun w : V3 =>
            ((v i - u i) * ((w i - u i) * h w) - (w i - u i) ^ 2 * h w) * g v j -
            ((v j - u j) * ((w i - u i) * h w) - (w i - u i) * (w j - u j) * h w) * g v i -
            ((v i - w i) * (w i - u i)) * η w * (f w * g w j))
          (g := fun w : V3 => ((v j - w j) * (w i - u i)) * η w * (f w * g w i))
          ((hi_t1.sub hi_t2).sub hi3) hi4,
        integral_sub
          (f := fun w : V3 =>
            ((v i - u i) * ((w i - u i) * h w) - (w i - u i) ^ 2 * h w) * g v j -
            ((v j - u j) * ((w i - u i) * h w) - (w i - u i) * (w j - u j) * h w) * g v i)
          (g := fun w : V3 => ((v i - w i) * (w i - u i)) * η w * (f w * g w j))
          (hi_t1.sub hi_t2) hi3,
        integral_sub hi_t1 hi_t2]
    rw [hsplit]
    -- Term 1 = -S * g v j
    have ht1 : ∫ w : V3, ((v i - u i) * ((w i - u i) * h w) - (w i - u i) ^ 2 * h w) * g v j =
        -S * g v j := by
      rw [integral_mul_const, integral_sub (hi_lin.const_mul _) hi_sq,
        integral_const_mul, hmean_zero i, mul_zero, zero_sub]
    -- Term 2 = 0
    have ht2 : ∫ w : V3, ((v j - u j) * ((w i - u i) * h w) - (w i - u i) * (w j - u j) * h w) * g v i =
        0 := by
      rw [integral_mul_const, integral_sub (hi_lin.const_mul _) hi_off,
        integral_const_mul, hmean_zero i, hcov_off]
      ring
    -- Term 3 via IBP on φ₁(w) = (v_i - w_i)(w_i - u_i) in j
    have hφ1_c1 : ContDiff ℝ 1 (fun w : V3 => (v i - w i) * (w i - u i)) :=
      (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)
    have hφ1_fd : ∀ (w : V3) (k : Fin 3),
        fderiv ℝ (fun z : V3 => (v i - z i) * (z i - u i)) w (EuclideanSpace.single k 1) =
          if i = k then (v i - w i) - (w i - u i) else 0 := by
      intro w k
      have hsub1 : HasFDerivAt (fun z : V3 => v i - z i) (-EuclideanSpace.proj (𝕜 := ℝ) i) w := by
        refine ((hasFDerivAt_const (v i) w).sub (hasFDerivAt_coord i w)).congr_fderiv ?_
        ext x; simp
      have hsub2 : HasFDerivAt (fun z : V3 => z i - u i) (EuclideanSpace.proj (𝕜 := ℝ) i) w :=
        (hasFDerivAt_coord i w).sub_const (u i)
      change fderiv ℝ ((fun z : V3 => v i - z i) * fun z : V3 => z i - u i) w
        (EuclideanSpace.single k 1) = _
      rw [(hsub1.mul hsub2).fderiv]
      simp only [add_apply, smul_apply, neg_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hφ1_bd : ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ w : V3, |(v i - w i) * (w i - u i)| ≤ Cφ * (1 + ‖w‖ ^ 2) := by
      refine ⟨2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2, by positivity, fun w => ?_⟩
      rw [abs_mul]
      have ha1 : |v i - w i| ≤ ‖v‖ + ‖w‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i))
      have hi1 : |w i - u i| ≤ ‖w‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i))
      exact (mul_le_mul ha1 hi1 (abs_nonneg _) (by positivity)).trans
        (by nlinarith [sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖), sq_nonneg (‖v‖ - ‖u‖),
          sq_nonneg (‖v‖ * ‖w‖), sq_nonneg (‖u‖ * ‖w‖),
          sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖u‖])
    have ht3 := hIb_int _ hφ1_c1 hφ1_bd
      ⟨0, le_rfl, fun w => by rw [hφ1_fd w j, ite_eq_right hij]; simp⟩
      ⟨2 + ‖v‖ + ‖u‖, by positivity, fun w => by
        rw [hφ1_fd w i, ite_eq_left rfl]
        have : |(v i - w i) - (w i - u i)| ≤ ‖v‖ + 2 * ‖w‖ + ‖u‖ := by
          have hv' : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hw' : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
          have hu' : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
          linarith [abs_sub (v i - w i) (w i - u i), abs_sub (v i) (w i), abs_sub (w i) (u i)]
        have hwsq : 2 * ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
        have h1 : ‖v‖ + 2 * ‖w‖ + ‖u‖ ≤ (2 + ‖v‖ + ‖u‖) * (1 + ‖w‖ ^ 2) := by
          nlinarith [norm_nonneg v, norm_nonneg u, sq_nonneg ‖w‖]
        exact this.trans h1⟩
      j (Or.inr rfl)
    rw [show (fun w : V3 => (fderiv ℝ (fun z : V3 => (v i - z i) * (z i - u i)) w
          (EuclideanSpace.single j 1) * η w +
        (v i - w i) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1)) * f w) =
      fun w : V3 => (v i - u i) * ((w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1) * f w) -
        ((w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f w) by
      ext w; rw [hφ1_fd w j, ite_eq_right hij]; ring] at ht3
    have hdη_lin : ∀ k l : Fin 3,
        Integrable fun w : V3 => (w k - u k) * fderiv ℝ η w (EuclideanSpace.single l 1) * f w := by
      intro k l
      refine ((hf_int.add hE).const_mul (Gη * (1 + ‖u‖))).mono'
        ((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
          ((hη_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
          hf.continuous).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hpos w)]
      have hk1 : |w k - u k| ≤ (1 + ‖u‖) * (1 + ‖w‖ ^ 2) := by
        have := (abs_sub (w k) (u k)).trans
          (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k))
        nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg u, sq_nonneg ‖w‖]
      simp only [Pi.add_apply]
      calc |w k - u k| * |fderiv ℝ η w (EuclideanSpace.single l 1)| * f w
          ≤ ((1 + ‖u‖) * (1 + ‖w‖ ^ 2)) * Gη * f w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hk1 (hGη w l) (abs_nonneg _) (by positivity)) (hpos w).le
        _ = Gη * (1 + ‖u‖) * (f w + ‖w‖ ^ 2 * f w) := by ring
    have hdη_quad : ∀ k1 k2 l : Fin 3,
        Integrable fun w : V3 => (w k1 - u k1) * (w k2 - u k2) *
          fderiv ℝ η w (EuclideanSpace.single l 1) * f w := by
      intro k1 k2 l
      refine ((hf_int.add hE).const_mul (Gη * (2 + 2 * ‖u‖ ^ 2))).mono'
        (((((EuclideanSpace.proj (𝕜 := ℝ) k1).continuous.sub continuous_const).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k2).continuous.sub continuous_const)).mul
          ((hη_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
          hf.continuous).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hpos w)]
      have h1 : |w k1 - u k1| ≤ ‖w‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k1)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k1))
      have h2 : |w k2 - u k2| ≤ ‖w‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k2)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k2))
      have hsq : (‖w‖ + ‖u‖) ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg (‖w‖ - ‖u‖), sq_nonneg ‖w‖, sq_nonneg ‖u‖]
      simp only [Pi.add_apply]
      calc |w k1 - u k1| * |w k2 - u k2| * |fderiv ℝ η w (EuclideanSpace.single l 1)| * f w
          ≤ (‖w‖ + ‖u‖) ^ 2 * Gη * f w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                (hGη w l) (abs_nonneg _) (sq_nonneg (‖w‖ + ‖u‖))) (hpos w).le
        _ ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) * Gη * f w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsq hGη0) (hpos w).le
        _ = Gη * (2 + 2 * ‖u‖ ^ 2) * (f w + ‖w‖ ^ 2 * f w) := by
          have hre : ∀ a b c d : ℝ, a * (1 + b) * c * d = c * a * (d + b * d) := fun _ _ _ _ => by ring
          exact hre _ _ _ _
    have hdη_sq_ij : Integrable fun w : V3 =>
        (w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f w :=
      (hdη_quad i i j).congr (ae_of_all _ fun w => by ring)
    rw [integral_sub
        (f := fun w : V3 => (v i - u i) * ((w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1) * f w))
        (g := fun w : V3 => (w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f w)
        ((hdη_lin i j).const_mul _) hdη_sq_ij,
      integral_const_mul] at ht3
    -- Term 4 via IBP on φ₂(w) = (v_j - w_j)(w_i - u_i) in i
    have hφ2_c1 : ContDiff ℝ 1 (fun w : V3 => (v j - w j) * (w i - u i)) :=
      (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)
    have hφ2_fd : ∀ (w : V3) (k : Fin 3),
        fderiv ℝ (fun z : V3 => (v j - z j) * (z i - u i)) w (EuclideanSpace.single k 1) =
          (if i = k then v j - w j else 0) - (if j = k then w i - u i else 0) := by
      intro w k
      have hsub1 : HasFDerivAt (fun z : V3 => v j - z j) (-EuclideanSpace.proj (𝕜 := ℝ) j) w := by
        refine ((hasFDerivAt_const (v j) w).sub (hasFDerivAt_coord j w)).congr_fderiv ?_
        ext x; simp
      have hsub2 : HasFDerivAt (fun z : V3 => z i - u i) (EuclideanSpace.proj (𝕜 := ℝ) i) w :=
        (hasFDerivAt_coord i w).sub_const (u i)
      change fderiv ℝ ((fun z : V3 => v j - z j) * fun z : V3 => z i - u i) w
        (EuclideanSpace.single k 1) = _
      rw [(hsub1.mul hsub2).fderiv]
      simp only [add_apply, smul_apply, neg_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hφ2_bd : ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ w : V3, |(v j - w j) * (w i - u i)| ≤ Cφ * (1 + ‖w‖ ^ 2) := by
      refine ⟨2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2, by positivity, fun w => ?_⟩
      rw [abs_mul]
      have ha1 : |v j - w j| ≤ ‖v‖ + ‖w‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j))
      have hi1 : |w i - u i| ≤ ‖w‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i))
      exact (mul_le_mul ha1 hi1 (abs_nonneg _) (by positivity)).trans
        (by nlinarith [sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖), sq_nonneg (‖v‖ - ‖u‖),
          sq_nonneg (‖v‖ * ‖w‖), sq_nonneg (‖u‖ * ‖w‖),
          sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖u‖])
    have ht4 := hIb_int _ hφ2_c1 hφ2_bd
      ⟨1 + ‖u‖, by positivity, fun w => by
        rw [hφ2_fd w j, ite_eq_right hij, ite_eq_left rfl, zero_sub, abs_neg]
        have := (abs_sub (w i) (u i)).trans
          (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i))
        have hw1 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
        have h1 : ‖w‖ + ‖u‖ ≤ (1 + ‖u‖) * (1 + ‖w‖ ^ 2) := by
          nlinarith [norm_nonneg u, sq_nonneg ‖w‖]
        exact this.trans h1⟩
      ⟨1 + ‖v‖, by positivity, fun w => by
        rw [hφ2_fd w i, ite_eq_left rfl, ite_eq_right (Ne.symm hij), sub_zero]
        have := (abs_sub (v j) (w j)).trans
          (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j))
        have hw1 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
        have h1 : ‖v‖ + ‖w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖ ^ 2) := by
          nlinarith [norm_nonneg v, sq_nonneg ‖w‖]
        exact this.trans h1⟩
      i (Or.inl rfl)
    rw [show (fun w : V3 => (fderiv ℝ (fun z : V3 => (v j - z j) * (z i - u i)) w
          (EuclideanSpace.single i 1) * η w +
        (v j - w j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1)) * f w) =
      fun w : V3 => ((v j - u j) * h w - (w j - u j) * h w) +
        ((v j - u j) * ((w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w) -
        ((w j - u j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w)) by
      ext w; rw [hφ2_fd w i, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]; simp only [h]; ring] at ht4
    have hj_lin : Integrable fun w : V3 => (w j - u j) * h w := by
      have hc := integrable_coord_mul hh0 hh_int hhE j
      exact (hc.sub (hh_int.const_mul (u j))).congr (ae_of_all _ fun w => by simp only [Pi.sub_apply]; ring)
    rw [integral_add
        (f := fun w : V3 => (v j - u j) * h w - (w j - u j) * h w)
        (g := fun w : V3 =>
          (v j - u j) * ((w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w) -
          (w j - u j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w)
        ((hh_int.const_mul _).sub hj_lin)
        (((hdη_lin i i).const_mul _).sub (hdη_quad j i i)),
      integral_sub (hh_int.const_mul _) hj_lin,
      integral_sub ((hdη_lin i i).const_mul _) (hdη_quad j i i),
      integral_const_mul, integral_const_mul, hmean_zero j, sub_zero,
      show (∫ w : V3, h w) = mass h from rfl] at ht4
    rw [ht1, ht2, ht3, ht4]
    simp only [Rfun]
    ring

/-- Desvillettes–Villani weighted cross-component Cauchy–Schwarz lower bound: for positive `C¹`
`f`, weights `η ≤ ω ≤ 1` with `(1+‖w‖²)² η(w)² ≤ Cη (1+‖w‖²) ω(w)` and bounded `∇η`, and
off-diagonal covariance entry `0` for `h = η f`, the weighted cross-component dissipation controls
`(S/2) ∫ ω f (∂_j log f)²` minus a lower-order remainder `S⁻¹ ∫ ω f R²`. -/
theorem weighted_cross_comp_sq_lb {f ω η : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hω0 : ∀ v, 0 < ω v) (hη0 : ∀ w, 0 < η w) (hη_le_ω : ∀ w, η w ≤ ω w)
    (hω_c1 : ContDiff ℝ 1 ω) (hη_c1 : ContDiff ℝ 1 η)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hI : Integrable fun v : V3 => ω v * (‖gradient f v‖ ^ 2 / f v))
    (i j : Fin 3) (hij : i ≠ j)
    (hm : 0 < mass (fun w => η w * f w))
    (hcov_off : ∫ w : V3, (w i - meanVelocity (fun w => η w * f w) i) *
      (w j - meanVelocity (fun w => η w * f w) j) * (η w * f w) = 0)
    (hlam_pos : 0 < ∫ w : V3, (w i - meanVelocity (fun w => η w * f w) i) ^ 2 * (η w * f w))
    (hω_le_one : ∀ v, ω v ≤ 1)
    (hη_le_one : ∀ w, η w ≤ 1)
    (hη_decay : ∃ Cη : ℝ, 0 ≤ Cη ∧
      ∀ w : V3, (1 + ‖w‖ ^ 2) ^ 2 * η w ^ 2 ≤ Cη * (1 + ‖w‖ ^ 2) * ω w)
    (hη_grad : ∃ Gη : ℝ, 0 ≤ Gη ∧
      ∀ (w : V3) (k : Fin 3), |fderiv ℝ η w (EuclideanSpace.single k 1)| ≤ Gη)
    (hdiss_int : Integrable fun p : V3 × V3 =>
      ω p.1 * f p.1 * (η p.2 * f p.2) *
        crossComp (p.1 - p.2) (gradient (fun v => Real.log (f v)) p.1 -
          gradient (fun v => Real.log (f v)) p.2) i j ^ 2) :
    let h : V3 → ℝ := fun w => η w * f w
    let u : V3 := meanVelocity h
    let S : ℝ := ∫ w : V3, (w i - u i) ^ 2 * h w
    let g : V3 → V3 := gradient (fun v => Real.log (f v))
    let Rfun : V3 → ℝ := fun v =>
      (v i - u i) * (∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1) * f w) -
      (∫ w : V3, (w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f w) -
      mass h * (v j - u j) -
      (v j - u j) * (∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w) +
      (∫ w : V3, (w j - u j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w)
    (2⁻¹ * S) * (∫ v : V3, ω v * f v * g v j ^ 2) -
        S⁻¹ * (∫ v : V3, ω v * f v * Rfun v ^ 2) ≤
      ∫ p : V3 × V3, ω p.1 * f p.1 * (η p.2 * f p.2) *
        crossComp (p.1 - p.2) (g p.1 - g p.2) i j ^ 2 := by
  intro h u S g Rfun
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg (hη0 w).le (hpos w).le
  have hh_int : Integrable h := hf_int.mono'
    (hη_c1.continuous.aestronglyMeasurable.mul hf.continuous.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hh0 w)]; exact mul_le_of_le_one_left (hpos w).le (hη_le_one w))
  have hhE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w := hE.mono'
    (continuous_norm.pow 2 |>.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh0 w))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hpos w).le (hη_le_one w)) (sq_nonneg _))
  have hmean_zero : ∀ k : Fin 3, ∫ w : V3, (w k - u k) * h w = 0 := by
    intro k
    have hc := integrable_coord_mul hh0 hh_int hhE k
    simp_rw [sub_mul]
    rw [integral_sub hc (hh_int.const_mul (u k)), integral_const_mul]
    have hu : u k = (mass h)⁻¹ * ∫ w : V3, w k * h w := by
      have hsm := integrable_smul_id_mul hh0 hh_int hhE
      change ((mass h)⁻¹ • ∫ w : V3, h w • w) k = _
      rw [PiLp.smul_apply, smul_eq_mul]
      congr 1
      have := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hsm
      simpa [mul_comm] using this.symm
    rw [hu, show (∫ w : V3, h w) = mass h from rfl]
    have hne : mass h ≠ 0 := hm.ne'
    field_simp
    ring
  obtain ⟨Cη, _, hCη⟩ := hη_decay
  obtain ⟨Gη, hGη0, hGη⟩ := hη_grad
  let _ := hη_le_ω
  have hterm_ibp : ∀ v : V3,
      ∫ w : V3, h w * (w i - u i) * crossComp (v - w) (g v - g w) i j =
        -S * g v j + Rfun v := fun v =>
    weighted_cross_term_ibp hf hpos hω0 hη0 hη_c1 hf_int hE hI i j hij hcov_off hη_le_one
      hCη hGη0 hGη hmean_zero v
  -- Pointwise Cauchy–Schwarz in w (for a.e. v where the w-slice is integrable), then integrate in v
  have hcs_v : ∀ v : V3,
      Integrable (fun w : V3 => h w * crossComp (v - w) (g v - g w) i j ^ 2) →
      (2⁻¹ * S) * g v j ^ 2 - S⁻¹ * Rfun v ^ 2 ≤
        ∫ w : V3, h w * crossComp (v - w) (g v - g w) i j ^ 2 := by
    intro v hqint
    have h1 := hterm_ibp v
    have hsq_int : Integrable fun w : V3 => h w * (w i - u i) ^ 2 :=
      (integrable_centered_prod hh0 hh_int hhE u i i).congr (ae_of_all _ fun w => by ring)
    have hcont_cross : Continuous fun w : V3 => crossComp (v - w) (g v - g w) i j := by
      have hlog : Continuous g := continuous_gradient_log hf hpos
      have hsub1 : Continuous fun w : V3 => v - w := continuous_const.sub continuous_id
      have hsub2 : Continuous fun w : V3 => g v - g w := continuous_const.sub hlog
      change Continuous fun w : V3 => (v - w) i * (g v - g w) j - (v - w) j * (g v - g w) i
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hsub1).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hsub2)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hsub1).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hsub2))
    have hprod_int : Integrable fun w : V3 =>
        h w * (w i - u i) * crossComp (v - w) (g v - g w) i j := by
      refine (hsq_int.add hqint).mono'
        (((hη_c1.continuous.mul hf.continuous).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const)).mul
          hcont_cross).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hh0 w)]
      simp only [Pi.add_apply]
      have := sq_nonneg (|w i - u i| - |crossComp (v - w) (g v - g w) i j|)
      rw [← sq_abs (w i - u i), ← sq_abs (crossComp (v - w) (g v - g w) i j)]
      nlinarith [hh0 w]
    set B := ∫ w : V3, h w * crossComp (v - w) (g v - g w) i j ^ 2
    set A := ∫ w : V3, h w * (w i - u i) * crossComp (v - w) (g v - g w) i j
    have hcs : (-S * g v j + Rfun v) ^ 2 ≤ S * B := by
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * S + 2 * t * A + B := by
        intro t
        have hnn : 0 ≤ ∫ w : V3, h w * (t * (w i - u i) + crossComp (v - w) (g v - g w) i j) ^ 2 :=
          integral_nonneg fun w => mul_nonneg (hh0 w) (sq_nonneg _)
        have hexp : (fun w : V3 => h w * (t * (w i - u i) + crossComp (v - w) (g v - g w) i j) ^ 2) =
            fun w : V3 => t ^ 2 * ((w i - u i) ^ 2 * h w) +
              2 * t * (h w * (w i - u i) * crossComp (v - w) (g v - g w) i j) +
              h w * crossComp (v - w) (g v - g w) i j ^ 2 := by
          ext w; ring
        have hsq_int' : Integrable fun w : V3 => (w i - u i) ^ 2 * h w :=
          hsq_int.congr (ae_of_all _ fun w => by ring)
        rw [hexp, integral_add
            (f := fun w : V3 => t ^ 2 * ((w i - u i) ^ 2 * h w) +
              2 * t * (h w * (w i - u i) * crossComp (v - w) (g v - g w) i j))
            (g := fun w : V3 => h w * crossComp (v - w) (g v - g w) i j ^ 2)
            ((hsq_int'.const_mul _).add (hprod_int.const_mul _)) hqint,
          integral_add (hsq_int'.const_mul _) (hprod_int.const_mul _),
          integral_const_mul, integral_const_mul] at hnn
        exact hnn
      have ht := hquad (-A / S)
      have hSne : S ≠ 0 := hlam_pos.ne'
      have hdisc : A ^ 2 ≤ S * B := by
        have ht' := mul_le_mul_of_nonneg_left ht hlam_pos.le
        have hcalc : S * ((-A / S) ^ 2 * S + 2 * (-A / S) * A + B) = S * B - A ^ 2 := by
          field_simp [hSne]
          ring
        linarith
      rwa [h1] at hdisc
    have hsq2 : 2⁻¹ * (S * g v j) ^ 2 - Rfun v ^ 2 ≤ (-S * g v j + Rfun v) ^ 2 := by
      nlinarith [sq_nonneg (S * g v j - 2 * Rfun v)]
    have hstep : 2⁻¹ * S ^ 2 * g v j ^ 2 - Rfun v ^ 2 ≤ S * B := by
      have : (S * g v j) ^ 2 = S ^ 2 * g v j ^ 2 := mul_pow S (g v j) 2
      linarith [hsq2.trans hcs]
    have hstep2 := mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 hlam_pos.le)
    have hSne : S ≠ 0 := hlam_pos.ne'
    have hlhs_eq : S⁻¹ * (2⁻¹ * S ^ 2 * g v j ^ 2 - Rfun v ^ 2) =
        2⁻¹ * S * g v j ^ 2 - S⁻¹ * Rfun v ^ 2 := by
      field_simp [hSne]
    have hrhs_eq : S⁻¹ * (S * B) = B := by
      rw [← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
    linarith
  have hae_qint : ∀ᵐ v : V3 ∂volume,
      Integrable fun w : V3 => h w * crossComp (v - w) (g v - g w) i j ^ 2 := by
    have hprod_int := (integrable_prod_iff hdiss_int.aestronglyMeasurable).1 hdiss_int
    filter_upwards [hprod_int.1] with v hv
    refine (hv.const_mul ((ω v * f v)⁻¹)).congr (ae_of_all _ fun w => ?_)
    have hne : ω v * f v ≠ 0 := (mul_pos (hω0 v) (hpos v)).ne'
    dsimp only [h, g]
    have hmul : (ω v * f v)⁻¹ * (ω v * f v * (η w * f w) *
        crossComp (v - w) (gradient (fun v => Real.log (f v)) v -
          gradient (fun v => Real.log (f v)) w) i j ^ 2) =
      η w * f w * crossComp (v - w) (gradient (fun v => Real.log (f v)) v -
        gradient (fun v => Real.log (f v)) w) i j ^ 2 := by
      rw [show ω v * f v * (η w * f w) *
          crossComp (v - w) (gradient (fun v => Real.log (f v)) v -
            gradient (fun v => Real.log (f v)) w) i j ^ 2 =
        (ω v * f v) * (η w * f w *
          crossComp (v - w) (gradient (fun v => Real.log (f v)) v -
            gradient (fun v => Real.log (f v)) w) i j ^ 2) by ring,
        ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact hmul
  -- Integrate over v using Fubini
  have hlhs_int1 : Integrable fun v : V3 => ω v * f v * g v j ^ 2 := by
    refine hI.mono'
      (((hω_c1.continuous.mul hf.continuous).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (continuous_gradient_log hf hpos)).pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hω0 v).le (hpos v).le) (sq_nonneg _)),
      mul_assoc,
      show f v * g v j ^ 2 = (gradient f v j) ^ 2 / f v by
        simp [g, gradient_log_eq (hf.differentiable one_ne_zero v) (hpos v).ne',
          div_eq_inv_mul]; field_simp]
    have hgk : (gradient f v j) ^ 2 ≤ ‖gradient f v‖ ^ 2 := by
      have : |gradient f v j| ≤ ‖gradient f v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f v) j
      rw [← sq_abs (gradient f v j)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgk (hpos v).le) (hω0 v).le
  have hlhs_int2 : Integrable fun v : V3 => ω v * f v * Rfun v ^ 2 := by
    set c0 : ℝ := ∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1) * f w
    set c1 : ℝ := ∫ w : V3, (w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f w
    set c2 : ℝ := ∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w
    set c3 : ℝ := ∫ w : V3, (w j - u j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f w
    set A : ℝ := (|c0| + mass h + |c2|) * ‖u‖ + |c1| + |c3|
    set B : ℝ := |c0| + mass h + |c2|
    refine ((hf_int.add hE).const_mul (2 * (A ^ 2 + B ^ 2))).mono'
      ((hω_c1.continuous.mul hf.continuous).mul (by
        change Continuous fun v : V3 => ((v i - u i) * c0 - c1 - mass h * (v j - u j) -
          (v j - u j) * c2 + c3) ^ 2
        fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hω0 v).le (hpos v).le) (sq_nonneg _))]
    have hRbd : |Rfun v| ≤ A + B * ‖v‖ := by
      have hvi : |v i - u i| ≤ ‖v‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i))
      have hvj : |v j - u j| ≤ ‖v‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j))
      have hdef : Rfun v = (v i - u i) * c0 - c1 - mass h * (v j - u j) -
          (v j - u j) * c2 + c3 := rfl
      rw [hdef]
      calc _ ≤ |(v i - u i) * c0| + |c1| + |mass h * (v j - u j)| + |(v j - u j) * c2| + |c3| := by
            linarith only [abs_add_le ((v i - u i) * c0 - c1 - mass h * (v j - u j) - (v j - u j) * c2) c3,
              abs_sub ((v i - u i) * c0 - c1 - mass h * (v j - u j)) ((v j - u j) * c2),
              abs_sub ((v i - u i) * c0 - c1) (mass h * (v j - u j)),
              abs_sub ((v i - u i) * c0) c1]
        _ = |v i - u i| * |c0| + |c1| + mass h * |v j - u j| + |v j - u j| * |c2| + |c3| := by
            rw [abs_mul (v i - u i) c0, abs_mul (mass h) (v j - u j), abs_mul (v j - u j) c2,
              abs_of_pos hm]
        _ ≤ (‖v‖ + ‖u‖) * |c0| + |c1| + mass h * (‖v‖ + ‖u‖) + (‖v‖ + ‖u‖) * |c2| + |c3| := by
            gcongr
        _ = A + B * ‖v‖ := by simp only [A, B]; ring
    have hRsq : Rfun v ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * (1 + ‖v‖ ^ 2) := by
      have h0 : Rfun v ^ 2 ≤ (A + B * ‖v‖) ^ 2 := by
        rw [← sq_abs (Rfun v)]
        exact pow_le_pow_left₀ (abs_nonneg _) hRbd 2
      have h1 : (A + B * ‖v‖) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2 * ‖v‖ ^ 2) := by
        have hs : 0 ≤ (A - B * ‖v‖) ^ 2 := sq_nonneg _
        have hm' : (B * ‖v‖) ^ 2 = B ^ 2 * ‖v‖ ^ 2 := mul_pow B ‖v‖ 2
        linarith only [hs, hm']
      have h2 : A ^ 2 + B ^ 2 * ‖v‖ ^ 2 ≤ (A ^ 2 + B ^ 2) * (1 + ‖v‖ ^ 2) := by
        have hs1 : 0 ≤ A ^ 2 * ‖v‖ ^ 2 := mul_nonneg (sq_nonneg A) (sq_nonneg ‖v‖)
        have hs2 : 0 ≤ B ^ 2 := sq_nonneg B
        linarith only [hs1, hs2]
      linarith only [h0, h1, h2]
    simp only [Pi.add_apply]
    calc ω v * f v * Rfun v ^ 2
        ≤ 1 * f v * Rfun v ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hω_le_one v) (hpos v).le)
            (sq_nonneg _)
      _ = f v * Rfun v ^ 2 := by ring
      _ ≤ f v * (2 * (A ^ 2 + B ^ 2) * (1 + ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hRsq (hpos v).le
      _ = 2 * (A ^ 2 + B ^ 2) * (f v + ‖v‖ ^ 2 * f v) := by
        have hre : ∀ x y z : ℝ, x * (2 * y * (1 + z)) = 2 * y * (x + z * x) := fun _ _ _ => by ring
        exact hre _ _ _
  calc (2⁻¹ * S) * (∫ v : V3, ω v * f v * g v j ^ 2) - S⁻¹ * (∫ v : V3, ω v * f v * Rfun v ^ 2)
      = ∫ v : V3, ((2⁻¹ * S) * (ω v * f v * g v j ^ 2) - S⁻¹ * (ω v * f v * Rfun v ^ 2)) := by
        rw [integral_sub (hlhs_int1.const_mul _) (hlhs_int2.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ ∫ v : V3, ω v * f v * ∫ w : V3, h w * crossComp (v - w) (g v - g w) i j ^ 2 := by
        refine integral_mono_ae ((hlhs_int1.const_mul _).sub (hlhs_int2.const_mul _)) ?_ ?_
        · have hint := hdiss_int.integral_prod_left
          exact hint.congr (ae_of_all _ fun v => by
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun w => by simp only [h, g]; ring))
        · filter_upwards [hae_qint] with v hv
          have hm' := mul_le_mul_of_nonneg_left (hcs_v v hv) (mul_pos (hω0 v) (hpos v)).le
          have heq : (2⁻¹ * S) * (ω v * f v * g v j ^ 2) - S⁻¹ * (ω v * f v * Rfun v ^ 2) =
              ω v * f v * (2⁻¹ * S * g v j ^ 2 - S⁻¹ * Rfun v ^ 2) := by ring
          linarith only [heq, hm']
    _ = ∫ p : V3 × V3, ω p.1 * f p.1 * (η p.2 * f p.2) *
          crossComp (p.1 - p.2) (g p.1 - g p.2) i j ^ 2 := by
        symm
        rw [show (∫ p : V3 × V3, ω p.1 * f p.1 * (η p.2 * f p.2) *
              crossComp (p.1 - p.2) (g p.1 - g p.2) i j ^ 2) =
            ∫ v : V3, ∫ w : V3, ω v * f v * (η w * f w) *
              crossComp (v - w) (g v - g w) i j ^ 2 from integral_prod _ hdiss_int]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w => by simp only [h, g]; ring)

end TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb
