import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.RealGrothendieckConstant.ConditionalHermiteTransforms

/-!
# Interior-Circle Fourth-Order Parseval Identity, Radial Tail Transfer, and Bivariate Euler Chain Rule

This module establishes the complex-circle differential and Fourier-analytic bridge for the
infinite odd tail of `multiGaussianPolyCoeff Φ P`:

1. **Interior-Circle Fourth-Order Parseval Identity and Radial-Limit Odd-Tail Theorem**
   (`sum_odd_pow_eight_sq_le_of_radial_fourth_deriv`, `odd_tail_le_of_radial_fourth_deriv_bound`):
   For any absolutely summable odd real sequence `c : ℕ → ℝ` (`c_{2k} = 0`), differentiating
   the interior circle series `θ ↦ ∑' m, c_m (r e^{iθ})^m` (`0 < r < 1`) four times term-by-term,
   integrating `‖·‖²` over the first quadrant `[0, π / 2]`, using exact odd cosine/sine
   orthogonality, and taking the radial limit `r → 1⁻` on finite partial sums eliminates all
   boundary `C⁴` regularity requirements at `|z| = 1` and yields
   `∑' j, |c (j + N + 2)| ≤ C₄ / √(14 * N^7)`.

2. **Bivariate Complex Mehler Series and Exact Fourth-Order Euler Chain Rule**
   (`radialCircleSeries_multiGaussianPolyCoeff_eq`, `hasDerivAt_complexMehlerPartial_comp`,
   `norm_fourthDeriv_mehlerCircle_le`):
   Evaluates `radialCircleSeries (multiGaussianPolyCoeff Φ P) r θ` as
   `complexMehlerPartial Φ 0 0 (evalComplexPoly P (r e^{iθ})) (-r e^{iθ})` and bounds its fourth
   angular derivative via the 14 bivariate partial derivatives `(p, s)` (`1 ≤ p + s ≤ 4`).
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real

noncomputable section

/-! ## Interior-Circle Power Series and Term-by-Term Fourth Angular Derivative -/

/-- Unit-circle phase `e^{i θ}` for `θ ∈ ℝ`. -/
def circleExp (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_circleExp (θ : ℝ) : ‖circleExp θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

lemma circleExp_pow (θ : ℝ) (m : ℕ) :
    (circleExp θ) ^ m = Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  unfold circleExp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma hasDerivAt_circleExp_pow (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (circleExp t) ^ m)
      (((m : ℂ) * Complex.I) * (circleExp θ) ^ m) θ := by
  have hrew : (fun t : ℝ => (circleExp t) ^ m) =
      fun t : ℝ => Complex.exp ((((m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    ext t; exact circleExp_pow t m
  rw [hrew, circleExp_pow θ m]
  have hlin : HasDerivAt (fun t : ℝ => (((m : ℝ) * t : ℝ) : ℂ) * Complex.I)
      ((m : ℂ) * Complex.I) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    convert (h1.ofReal_comp.mul_const Complex.I) using 1
  convert hlin.cexp using 1
  ring
/-- `k`-th angular derivative series of `∑' m, c_m (r e^{i θ})^m` on an interior circle `0 ≤ r < 1`. -/
def radialCircleDeriv (c : ℕ → ℝ) (k : ℕ) (r θ : ℝ) : ℂ :=
  ∑' m : ℕ, (((m : ℂ) * Complex.I) ^ k * ((c m * r ^ m : ℝ) : ℂ)) * (circleExp θ) ^ m

/-- Interior-circle power series `radialCircleSeries c r θ = radialCircleDeriv c 0 r θ`. -/
abbrev radialCircleSeries (c : ℕ → ℝ) (r θ : ℝ) : ℂ :=
  radialCircleDeriv c 0 r θ

private lemma summable_pow_mul_abs_mul_geometric {c : ℕ → ℝ}
    (hsum : Summable (fun m : ℕ => |c m|)) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ k * |c m| * r ^ m) := by
  let M : ℝ := ∑' n : ℕ, |c n|
  have hle_M : ∀ m : ℕ, |c m| ≤ M := fun m =>
    hsum.le_tsum m fun _ _ => abs_nonneg _
  have hgeom : Summable (fun m : ℕ => (m : ℝ) ^ k * r ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  refine Summable.of_nonneg_of_le
    (fun m => by positivity)
    (fun m => ?_)
    (hgeom.mul_left M)
  calc
    (m : ℝ) ^ k * |c m| * r ^ m
        ≤ (m : ℝ) ^ k * M * r ^ m := by
          have := mul_le_mul_of_nonneg_left (hle_M m) (pow_nonneg (Nat.cast_nonneg m) k)
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 m)
    _ = M * ((m : ℝ) ^ k * r ^ m) := by ring

lemma hasDerivAt_radialCircleDeriv {c : ℕ → ℝ}
    (hsum : Summable (fun m : ℕ => |c m|)) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : ℝ) :
    HasDerivAt (radialCircleDeriv c k r) (radialCircleDeriv c (k + 1) r θ) θ := by
  let u : ℕ → ℝ := fun m => (m : ℝ) ^ (k + 1) * |c m| * r ^ m
  have hu : Summable u := summable_pow_mul_abs_mul_geometric hsum (k + 1) hr0 hr1
  let g : ℕ → ℝ → ℂ := fun m t =>
    (((m : ℂ) * Complex.I) ^ k * ((c m * r ^ m : ℝ) : ℂ)) * (circleExp t) ^ m
  let g' : ℕ → ℝ → ℂ := fun m t =>
    (((m : ℂ) * Complex.I) ^ (k + 1) * ((c m * r ^ m : ℝ) : ℂ)) * (circleExp t) ^ m
  have hg : ∀ m t, HasDerivAt (g m) (g' m t) t := by
    intro m t
    convert ((hasDerivAt_circleExp_pow m t).const_mul
      (((m : ℂ) * Complex.I) ^ k * ((c m * r ^ m : ℝ) : ℂ))) using 1
    dsimp [g']
    rw [pow_succ]
    ring
  have hg_bd : ∀ m t, ‖g' m t‖ ≤ u m := by
    intro m t
    dsimp [g', u]
    have hI : ‖((m : ℂ) * Complex.I) ^ (k + 1)‖ = (m : ℝ) ^ (k + 1) := by
      rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    have hc : ‖((c m * r ^ m : ℝ) : ℂ)‖ = |c m| * r ^ m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
    have he : ‖(circleExp t) ^ m‖ = 1 := by
      rw [norm_pow, norm_circleExp, one_pow]
    rw [norm_mul, norm_mul, hI, hc, he, mul_one, mul_assoc]
  have hg0 : Summable (fun m : ℕ => g m 0) := by
    refine Summable.of_norm_bounded
      (g := fun m => (m : ℝ) ^ k * |c m| * r ^ m)
      (summable_pow_mul_abs_mul_geometric hsum k hr0 hr1) fun m => ?_
    dsimp [g]
    have hI : ‖((m : ℂ) * Complex.I) ^ k‖ = (m : ℝ) ^ k := by
      rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    have hc : ‖((c m * r ^ m : ℝ) : ℂ)‖ = |c m| * r ^ m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
    have he : ‖(circleExp 0) ^ m‖ = 1 := by
      rw [norm_pow, norm_circleExp, one_pow]
    rw [norm_mul, norm_mul, hI, hc, he, mul_one, mul_assoc]
  exact hasDerivAt_tsum hu hg hg_bd hg0 θ
/-! ## First-Quadrant Odd Trigonometric Orthonormality and Radial Fourth-Order Bessel Bound -/

private lemma integral_cos_two_int_mul_half_pi {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (0 : ℝ)..(π / 2), Real.cos (2 * (k : ℝ) * θ)) = 0 := by
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun t : ℝ => Real.sin (2 * (k : ℝ) * t) / (2 * (k : ℝ)))
        (Real.cos (2 * (k : ℝ) * θ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ => 2 * (k : ℝ) * t) (2 * (k : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * (k : ℝ))
    convert hlin.sin.div_const (2 * (k : ℝ)) using 1
    field_simp [hk_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * (k : ℝ) * θ)).intervalIntegrable 0 (π / 2))]
  have htop : 2 * (k : ℝ) * (π / 2) = (k : ℝ) * π := by ring
  rw [htop, Real.sin_int_mul_pi k]
  simp

private lemma integral_Icc_oddCosBasis_mul (i j : ℕ) :
    (∫ θ in Set.Icc (0 : ℝ) (π / 2),
      ((2 / √π) * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ)) *
        ((2 / √π) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))) =
      if i = j then 1 else 0 := by
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  have hprod : ∀ θ : ℝ,
      ((2 / √π) * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ)) *
        ((2 / √π) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) =
      (2 / π) * (Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ) +
        Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)) := by
    intro θ
    have hsq : (2 / √π) * (2 / √π) = 4 / π := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hpi_pos)]
      norm_num
    have htrig : 2 * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ) *
        Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) =
        Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ) +
          Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ) := by
      have ha : 2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ =
          (((2 * i + 1 : ℕ) : ℝ) * θ) - (((2 * j + 1 : ℕ) : ℝ) * θ) := by push_cast; ring
      have hb : 2 * ((i + j + 1 : ℤ) : ℝ) * θ =
          (((2 * i + 1 : ℕ) : ℝ) * θ) + (((2 * j + 1 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    calc
      ((2 / √π) * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ)) *
          ((2 / √π) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))
          = ((2 / √π) * (2 / √π)) *
              (Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ) *
                Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) := by ring
      _ = (2 / π) * (2 * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ) *
            Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) := by rw [hsq]; ring
      _ = (2 / π) * (Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ) +
            Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)) := by rw [htrig]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ)).intervalIntegrable 0 (π / 2))
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)).intervalIntegrable 0 (π / 2))]
  have hsum_int : (∫ θ in (0 : ℝ)..(π / 2), Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)) = 0 := by
    simpa using integral_cos_two_int_mul_half_pi (k := (i : ℤ) + (j : ℤ) + 1) (by omega)
  rw [hsum_int, add_zero]
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij, sub_self]
    simp [ne_of_gt hpi_pos]
  · rw [ite_eq_right hij]
    have hdiff_ne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    have hd : (∫ θ in (0 : ℝ)..(π / 2), Real.cos (2 * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) = 0 :=
      integral_cos_two_int_mul_half_pi hdiff_ne
    push_cast at hd ⊢
    rw [hd, mul_zero]

private lemma integral_Icc_oddSinBasis_mul (i j : ℕ) :
    (∫ θ in Set.Icc (0 : ℝ) (π / 2),
      ((2 / √π) * Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ)) *
        ((2 / √π) * Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ))) =
      if i = j then 1 else 0 := by
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  have hprod : ∀ θ : ℝ,
      ((2 / √π) * Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ)) *
        ((2 / √π) * Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
      (2 / π) * (Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ) -
        Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)) := by
    intro θ
    have hsq : (2 / √π) * (2 / √π) = 4 / π := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hpi_pos)]
      norm_num
    have htrig : 2 * Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ) *
        Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ) =
        Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ) -
          Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ) := by
      have ha : 2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ =
          (((2 * i + 1 : ℕ) : ℝ) * θ) - (((2 * j + 1 : ℕ) : ℝ) * θ) := by push_cast; ring
      have hb : 2 * ((i + j + 1 : ℤ) : ℝ) * θ =
          (((2 * i + 1 : ℕ) : ℝ) * θ) + (((2 * j + 1 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    calc
      ((2 / √π) * Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ)) *
          ((2 / √π) * Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ))
          = ((2 / √π) * (2 / √π)) *
              (Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ) *
                Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ)) := by ring
      _ = (2 / π) * (2 * Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ) *
            Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ)) := by rw [hsq]; ring
      _ = (2 / π) * (Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ) -
            Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)) := by rw [htrig]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * ((i : ℤ) - (j : ℤ) : ℝ) * θ)).intervalIntegrable 0 (π / 2))
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)).intervalIntegrable 0 (π / 2))]
  have hsum_int : (∫ θ in (0 : ℝ)..(π / 2), Real.cos (2 * ((i + j + 1 : ℤ) : ℝ) * θ)) = 0 := by
    simpa using integral_cos_two_int_mul_half_pi (k := (i : ℤ) + (j : ℤ) + 1) (by omega)
  rw [hsum_int, sub_zero]
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij, sub_self]
    simp [ne_of_gt hpi_pos]
  · rw [ite_eq_right hij]
    have hdiff_ne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    have hd : (∫ θ in (0 : ℝ)..(π / 2), Real.cos (2 * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) = 0 :=
      integral_cos_two_int_mul_half_pi hdiff_ne
    push_cast at hd ⊢
    rw [hd, mul_zero]
private lemma continuous_radialCircleDeriv {c : ℕ → ℝ}
    (hsum : Summable (fun m : ℕ => |c m|)) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (radialCircleDeriv c k r) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (hasDerivAt_radialCircleDeriv hsum k hr0 hr1 θ).continuousAt

private lemma radialCircleDeriv_four_re_im {c : ℕ → ℝ}
    (hsum : Summable (fun m : ℕ => |c m|)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (radialCircleDeriv c 4 r θ).re =
      (∑' m : ℕ, ((m : ℝ) ^ 4 * c m * r ^ m) * Real.cos ((m : ℝ) * θ)) ∧
    (radialCircleDeriv c 4 r θ).im =
      (∑' m : ℕ, ((m : ℝ) ^ 4 * c m * r ^ m) * Real.sin ((m : ℝ) * θ)) := by
  let g : ℕ → ℂ := fun m =>
    (((m : ℂ) * Complex.I) ^ 4 * ((c m * r ^ m : ℝ) : ℂ)) * (circleExp θ) ^ m
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded
      (g := fun m => (m : ℝ) ^ 4 * |c m| * r ^ m)
      (summable_pow_mul_abs_mul_geometric hsum 4 hr0 hr1) fun m => ?_
    dsimp [g]
    have hI : ‖((m : ℂ) * Complex.I) ^ 4‖ = (m : ℝ) ^ 4 := by
      rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    have hc : ‖((c m * r ^ m : ℝ) : ℂ)‖ = |c m| * r ^ m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
    have he : ‖(circleExp θ) ^ m‖ = 1 := by
      rw [norm_pow, norm_circleExp, one_pow]
    rw [norm_mul, norm_mul, hI, hc, he, mul_one, mul_assoc]
  have hterm : ∀ m : ℕ, g m =
      (((m : ℝ) ^ 4 * c m * r ^ m : ℝ) : ℂ) *
        Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    intro m
    dsimp [g]
    rw [circleExp_pow θ m]
    congr 1
    have hI4 : ((m : ℂ) * Complex.I) ^ 4 = ((m : ℝ) ^ 4 : ℂ) := by
      rw [mul_pow]
      have : Complex.I ^ 4 = 1 := by
        calc
          Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [this, mul_one]
      push_cast; rfl
    rw [hI4]
    push_cast; ring
  constructor
  · change (∑' m : ℕ, g m).re = _
    have hre := Complex.reCLM.map_tsum hg_sum
    dsimp at hre
    rw [hre]
    refine tsum_congr fun m => ?_
    rw [hterm m, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · change (∑' m : ℕ, g m).im = _
    have him := Complex.imCLM.map_tsum hg_sum
    dsimp at him
    rw [him]
    refine tsum_congr fun m => ?_
    rw [hterm m, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **Interior-Circle Fourth-Order First-Quadrant Bessel Bound**:
For any odd sequence `c : ℕ → ℝ` (`c_{2k} = 0`, `∑ |c_m| < ∞`), any radius `r ∈ [0, 1)`, and
every `K : ℕ`,
`∑ k ∈ Finset.range K, (k : ℝ)^8 * (c k)^2 * r^(2 * k) ≤
  (2 / π) * ∫ θ in Set.Icc 0 (π / 2), ‖radialCircleDeriv c 4 r θ‖^2`. -/
theorem sum_pow_eight_sq_radial_le_integral_fourthDeriv {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2 * r ^ (2 * k)) ≤
      (2 / π) * ∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2 := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (π / 2))
  have : IsFiniteMeasure μI := ⟨by
    dsimp [μI]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let a : ℕ → ℝ := fun m => (m : ℝ) ^ 4 * c m * r ^ m
  have ha_abs : ∀ m : ℕ, |a m| = (m : ℝ) ^ 4 * |c m| * r ^ m := by
    intro m
    dsimp [a]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 4),
      abs_of_nonneg (pow_nonneg hr0 m)]
  have ha_sum : Summable (fun m : ℕ => |a m|) :=
    (summable_pow_mul_abs_mul_geometric hsum 4 hr0 hr1).congr fun m => (ha_abs m).symm
  have ha_even : ∀ m : ℕ, Even m → a m = 0 := by
    intro m hm; dsimp [a]; rw [heven m hm, mul_zero, zero_mul]
  let Fre : ℝ → ℝ := fun θ => (radialCircleDeriv c 4 r θ).re
  let Fim : ℝ → ℝ := fun θ => (radialCircleDeriv c 4 r θ).im
  have hcont_F : Continuous (radialCircleDeriv c 4 r) :=
    continuous_radialCircleDeriv hsum 4 hr0 hr1
  let M_bd : ℝ := ∑' m : ℕ, |a m|
  have hF_bd : ∀ θ : ℝ, ‖radialCircleDeriv c 4 r θ‖ ≤ M_bd := by
    intro θ
    unfold radialCircleDeriv
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) ha_sum
      have hI : ‖((m : ℂ) * Complex.I) ^ 4‖ = (m : ℝ) ^ 4 := by
        rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
      have hc : ‖((c m * r ^ m : ℝ) : ℂ)‖ = |c m| * r ^ m := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
      have he : ‖(circleExp θ) ^ m‖ = 1 := by rw [norm_pow, norm_circleExp, one_pow]
      rw [norm_mul, norm_mul, hI, hc, he, mul_one, ha_abs m, mul_assoc]
    · refine le_of_eq (tsum_congr fun m => ?_)
      have hI : ‖((m : ℂ) * Complex.I) ^ 4‖ = (m : ℝ) ^ 4 := by
        rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
      have hc : ‖((c m * r ^ m : ℝ) : ℂ)‖ = |c m| * r ^ m := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
      have he : ‖(circleExp θ) ^ m‖ = 1 := by rw [norm_pow, norm_circleExp, one_pow]
      rw [norm_mul, norm_mul, hI, hc, he, mul_one, ha_abs m, mul_assoc]
  have hFre_mem : MemLp Fre 2 μI :=
    MemLp.of_bound (Complex.continuous_re.comp hcont_F).measurable.aestronglyMeasurable M_bd
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hF_bd θ))
  have hFim_mem : MemLp Fim 2 μI :=
    MemLp.of_bound (Complex.continuous_im.comp hcont_F).measurable.aestronglyMeasurable M_bd
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (hF_bd θ))
  let φc : ℕ → ℝ → ℝ := fun i θ => (2 / √π) * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ)
  let φs : ℕ → ℝ → ℝ := fun i θ => (2 / √π) * Real.sin (((2 * i + 1 : ℕ) : ℝ) * θ)
  have hφc_mem : ∀ i : ℕ, MemLp (φc i) 2 μI := fun i =>
    MemLp.of_bound (by dsimp [φc]; fun_prop : Continuous (φc i)).measurable.aestronglyMeasurable
      (2 / √π) (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]; dsimp [φc]; rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  have hφs_mem : ∀ i : ℕ, MemLp (φs i) 2 μI := fun i =>
    MemLp.of_bound (by dsimp [φs]; fun_prop : Continuous (φs i)).measurable.aestronglyMeasurable
      (2 / √π) (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]; dsimp [φs]; rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  have hproj_cos : ∀ i : ℕ, (∫ θ, Fre θ * φc i θ ∂μI) = (√π / 2) * a (2 * i + 1) := by
    intro i
    let S_fn : ℕ → ℝ → ℝ := fun M θ =>
      (∑ m ∈ Finset.range (2 * M), a m * Real.cos ((m : ℝ) * θ)) * φc i θ
    have htend_int :
        Tendsto (fun M : ℕ => ∫ θ, S_fn M θ ∂μI) atTop
          (nhds (∫ θ, Fre θ * φc i θ ∂μI)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ => M_bd * (2 / √π))
        (fun M => (by dsimp [S_fn, φc]; fun_prop : Continuous (S_fn M)).measurable.aestronglyMeasurable)
        (integrable_const _)
        (fun M => Filter.Eventually.of_forall fun θ => ?_)
        (Filter.Eventually.of_forall fun θ => ?_)
      · rw [Real.norm_eq_abs]; dsimp only [S_fn]
        rw [abs_mul]
        have h1 : |∑ m ∈ Finset.range (2 * M), a m * Real.cos ((m : ℝ) * θ)| ≤ M_bd := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun m _ => ?_).trans
            (ha_sum.sum_le_tsum (Finset.range (2 * M)) fun _ _ => abs_nonneg _)
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        have h2 : |φc i θ| ≤ 2 / √π := by
          dsimp [φc]
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
      · have hre := (radialCircleDeriv_four_re_im hsum hr0 hr1 θ).1
        dsimp [S_fn, Fre]
        rw [hre]
        have hhas : HasSum (fun m : ℕ => a m * Real.cos ((m : ℝ) * θ))
            (∑' m : ℕ, a m * Real.cos ((m : ℝ) * θ)) :=
          (Summable.of_norm_bounded ha_sum fun m => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).hasSum
        exact (hhas.tendsto_sum_nat.comp
          (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).mul_const (φc i θ)
    have heval_M : ∀ M : ℕ, i < M → (∫ θ, S_fn M θ ∂μI) = (√π / 2) * a (2 * i + 1) := by
      intro M hiM
      have hpair : ∀ θ : ℝ, S_fn M θ =
          ∑ j ∈ Finset.range M,
            ((√π / 2) * a (2 * j + 1)) * (φc j θ * φc i θ) := by
        intro θ
        dsimp [S_fn]
        have h2M : ∀ N : ℕ,
            (∑ m ∈ Finset.range (2 * N), a m * Real.cos ((m : ℝ) * θ)) =
              ∑ j ∈ Finset.range N, a (2 * j + 1) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) := by
          intro N
          induction N with
          | zero => simp
          | succ n ih =>
              have hsp : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
              rw [hsp, Finset.sum_range_succ, Finset.sum_range_succ, ih,
                ha_even (2 * n) (even_two_mul n), zero_mul, add_zero, ← Finset.sum_range_succ]
        rw [h2M M, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [φc]
        have hpi_ne : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
        field_simp [hpi_ne]
      simp_rw [hpair]
      rw [integral_finsetSum (Finset.range M) (f := fun j θ =>
          ((√π / 2) * a (2 * j + 1)) * (φc j θ * φc i θ)) fun j _ =>
        ((hφc_mem j).integrable_mul (hφc_mem i)).const_mul _]
      simp_rw [integral_const_mul]
      have hortho : ∀ j : ℕ, (∫ θ, φc j θ * φc i θ ∂μI) = if j = i then 1 else 0 :=
        fun j => integral_Icc_oddCosBasis_mul j i
      simp_rw [hortho]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, mul_one]
      · intro j _ hne; rw [ite_eq_right hne, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hiM))
    have htend_const :
        Tendsto (fun M : ℕ => ∫ θ, S_fn M θ ∂μI) atTop (nhds ((√π / 2) * a (2 * i + 1))) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨i + 1, fun M hM =>
        (heval_M M (by omega)).symm⟩)
    exact tendsto_nhds_unique htend_int htend_const
  have hproj_sin : ∀ i : ℕ, (∫ θ, Fim θ * φs i θ ∂μI) = (√π / 2) * a (2 * i + 1) := by
    intro i
    let S_fn : ℕ → ℝ → ℝ := fun M θ =>
      (∑ m ∈ Finset.range (2 * M), a m * Real.sin ((m : ℝ) * θ)) * φs i θ
    have htend_int :
        Tendsto (fun M : ℕ => ∫ θ, S_fn M θ ∂μI) atTop
          (nhds (∫ θ, Fim θ * φs i θ ∂μI)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ => M_bd * (2 / √π))
        (fun M => (by dsimp [S_fn, φs]; fun_prop : Continuous (S_fn M)).measurable.aestronglyMeasurable)
        (integrable_const _)
        (fun M => Filter.Eventually.of_forall fun θ => ?_)
        (Filter.Eventually.of_forall fun θ => ?_)
      · rw [Real.norm_eq_abs]; dsimp only [S_fn]
        rw [abs_mul]
        have h1 : |∑ m ∈ Finset.range (2 * M), a m * Real.sin ((m : ℝ) * θ)| ≤ M_bd := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun m _ => ?_).trans
            (ha_sum.sum_le_tsum (Finset.range (2 * M)) fun _ _ => abs_nonneg _)
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        have h2 : |φs i θ| ≤ 2 / √π := by
          dsimp [φs]
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
      · have him := (radialCircleDeriv_four_re_im hsum hr0 hr1 θ).2
        dsimp [S_fn, Fim]
        rw [him]
        have hhas : HasSum (fun m : ℕ => a m * Real.sin ((m : ℝ) * θ))
            (∑' m : ℕ, a m * Real.sin ((m : ℝ) * θ)) :=
          (Summable.of_norm_bounded ha_sum fun m => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).hasSum
        exact (hhas.tendsto_sum_nat.comp
          (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).mul_const (φs i θ)
    have heval_M : ∀ M : ℕ, i < M → (∫ θ, S_fn M θ ∂μI) = (√π / 2) * a (2 * i + 1) := by
      intro M hiM
      have hpair : ∀ θ : ℝ, S_fn M θ =
          ∑ j ∈ Finset.range M,
            ((√π / 2) * a (2 * j + 1)) * (φs j θ * φs i θ) := by
        intro θ
        dsimp [S_fn]
        have h2M : ∀ N : ℕ,
            (∑ m ∈ Finset.range (2 * N), a m * Real.sin ((m : ℝ) * θ)) =
              ∑ j ∈ Finset.range N, a (2 * j + 1) * Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ) := by
          intro N
          induction N with
          | zero => simp
          | succ n ih =>
              have hsp : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
              rw [hsp, Finset.sum_range_succ, Finset.sum_range_succ, ih,
                ha_even (2 * n) (even_two_mul n), zero_mul, add_zero, ← Finset.sum_range_succ]
        rw [h2M M, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [φs]
        have hpi_ne : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
        field_simp [hpi_ne]
      simp_rw [hpair]
      rw [integral_finsetSum (Finset.range M) (f := fun j θ =>
          ((√π / 2) * a (2 * j + 1)) * (φs j θ * φs i θ)) fun j _ =>
        ((hφs_mem j).integrable_mul (hφs_mem i)).const_mul _]
      simp_rw [integral_const_mul]
      have hortho : ∀ j : ℕ, (∫ θ, φs j θ * φs i θ ∂μI) = if j = i then 1 else 0 :=
        fun j => integral_Icc_oddSinBasis_mul j i
      simp_rw [hortho]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, mul_one]
      · intro j _ hne; rw [ite_eq_right hne, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hiM))
    have htend_const :
        Tendsto (fun M : ℕ => ∫ θ, S_fn M θ ∂μI) atTop (nhds ((√π / 2) * a (2 * i + 1))) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨i + 1, fun M hM =>
        (heval_M M (by omega)).symm⟩)
    exact tendsto_nhds_unique htend_int htend_const
  have hb_c := bessel_sum_sq_le_integral_sq hφc_mem integral_Icc_oddCosBasis_mul
    hFre_mem (Finset.range K)
  have hb_s := bessel_sum_sq_le_integral_sq hφs_mem integral_Icc_oddSinBasis_mul
    hFim_mem (Finset.range K)
  simp_rw [hproj_cos] at hb_c
  simp_rw [hproj_sin] at hb_s
  have hnorm_sq :
      (∫ θ, (Fre θ) ^ 2 ∂μI) + (∫ θ, (Fim θ) ^ 2 ∂μI) =
        ∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2 := by
    have hi_re : Integrable (fun θ => (Fre θ) ^ 2) μI := hFre_mem.integrable_sq
    have hi_im : Integrable (fun θ => (Fim θ) ^ 2) μI := hFim_mem.integrable_sq
    rw [← integral_add hi_re hi_im]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp [Fre, Fim]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsum_odd :
      (∑ i ∈ Finset.range K, ((√π / 2) * a (2 * i + 1)) ^ 2) +
        (∑ i ∈ Finset.range K, ((√π / 2) * a (2 * i + 1)) ^ 2) =
      (π / 2) * ∑ i ∈ Finset.range K, (a (2 * i + 1)) ^ 2 := by
    rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : (√π) ^ 2 = π := Real.sq_sqrt (le_of_lt Real.pi_pos)
    calc
      2 * ((√π / 2) * a (2 * i + 1)) ^ 2
          = ((√π) ^ 2 / 2) * (a (2 * i + 1)) ^ 2 := by ring
      _ = (π / 2) * (a (2 * i + 1)) ^ 2 := by rw [hsq]
  have hle_2K :
      (∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2 * r ^ (2 * k)) ≤
        ∑ i ∈ Finset.range K, (a (2 * i + 1)) ^ 2 := by
    have h2K_eq : ∀ M : ℕ,
        (∑ k ∈ Finset.range (2 * M), (a k) ^ 2) =
          ∑ i ∈ Finset.range M, (a (2 * i + 1)) ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ n ih =>
          have hsp : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
          rw [hsp, Finset.sum_range_succ, Finset.sum_range_succ, ih,
            ha_even (2 * n) (even_two_mul n), sq, mul_zero, add_zero, ← Finset.sum_range_succ]
    rw [← h2K_eq K]
    refine (Finset.sum_congr rfl fun k _ => ?_).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ => sq_nonneg _)
    dsimp [a]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  have htot : (π / 2) * (∑ i ∈ Finset.range K, (a (2 * i + 1)) ^ 2) ≤
      ∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2 := by
    linarith
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  calc
    (∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2 * r ^ (2 * k))
        ≤ ∑ i ∈ Finset.range K, (a (2 * i + 1)) ^ 2 := hle_2K
    _ ≤ (2 / π) * ∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2 := by
          have hdiv : (∑ i ∈ Finset.range K, (a (2 * i + 1)) ^ 2) ≤
              (∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2) / (π / 2) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < π / 2)).mpr (by linarith)
          convert hdiv using 1
          ring

/-- Piecewise two-arc `L²` bound on `[0, π / 2]`: splitting at `θ₀ ∈ [0, π / 2]` where
`‖F θ‖ ≤ B₁` on `[0, θ₀]` and `‖F θ‖ ≤ B₂` on `[θ₀, π / 2]` bounds
`∫ θ in Set.Icc 0 (π / 2), ‖F θ‖^2 ≤ θ₀ * B₁^2 + (π / 2 - θ₀) * B₂^2`. -/
lemma integral_Icc_norm_sq_le_two_arcs {F : ℝ → ℂ} (hcont : Continuous F)
    {θ₀ B₁ B₂ : ℝ} (h0 : 0 ≤ θ₀) (h1 : θ₀ ≤ π / 2)
    (hB₁ : ∀ θ ∈ Set.Icc (0 : ℝ) θ₀, ‖F θ‖ ≤ B₁)
    (hB₂ : ∀ θ ∈ Set.Icc θ₀ (π / 2), ‖F θ‖ ≤ B₂) :
    (∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖F θ‖ ^ 2) ≤
      θ₀ * B₁ ^ 2 + (π / 2 - θ₀) * B₂ ^ 2 := by
  let g : ℝ → ℝ := fun θ => ‖F θ‖ ^ 2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi2,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 θ₀) (hg.intervalIntegrable θ₀ (π / 2))]
  have hleft : (∫ θ in (0 : ℝ)..θ₀, g θ) ≤ θ₀ * B₁ ^ 2 := by
    calc
      (∫ θ in (0 : ℝ)..θ₀, g θ)
          ≤ ∫ _ in (0 : ℝ)..θ₀, B₁ ^ 2 :=
            intervalIntegral.integral_mono_on h0 (hg.intervalIntegrable 0 θ₀)
              intervalIntegrable_const
              (fun θ hθ => pow_le_pow_left₀ (norm_nonneg (F θ)) (hB₁ θ hθ) 2)
      _ = θ₀ * B₁ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hright : (∫ θ in θ₀..(π / 2), g θ) ≤ (π / 2 - θ₀) * B₂ ^ 2 := by
    calc
      (∫ θ in θ₀..(π / 2), g θ)
          ≤ ∫ _ in θ₀..(π / 2), B₂ ^ 2 :=
            intervalIntegral.integral_mono_on h1 (hg.intervalIntegrable θ₀ (π / 2))
              intervalIntegrable_const
              (fun θ hθ => pow_le_pow_left₀ (norm_nonneg (F θ)) (hB₂ θ hθ) 2)
      _ = (π / 2 - θ₀) * B₂ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- Radial-limit `r → 1⁻` transfer from uniform interior fourth-derivative `L²` bounds to the
unattenuated eighth-moment partial sums `∑_{k < K} k^8 c_k^2 ≤ C^2`. -/
theorem sum_pow_eight_sq_le_of_radial_fourthDeriv_bound {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {C : ℝ}
    (hC : ∀ r : ℝ, 0 < r → r < 1 →
      (2 / π) * (∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2) ≤ C ^ 2)
    (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2) ≤ C ^ 2 := by
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_pos : ∀ n : ℕ, 0 < rn n := by
    intro n
    dsimp [rn]
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hdiv : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hgt
    linarith
  have hrn_lt : ∀ n : ℕ, rn n < 1 := by
    intro n
    dsimp [rn]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hrn_tend : Tendsto rn atTop (nhds 1) := by
    have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      refine (hbase.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      dsimp
      push_cast
      ring
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
  let S : ℝ → ℝ := fun r => ∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2 * r ^ (2 * k)
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_tend : Tendsto (fun n : ℕ => S (rn n)) atTop (nhds (S 1)) :=
    (hS_cont.tendsto 1).comp hrn_tend
  have hS_le : ∀ n : ℕ, S (rn n) ≤ C ^ 2 := fun n =>
    (sum_pow_eight_sq_radial_le_integral_fourthDeriv heven hsum
      (le_of_lt (hrn_pos n)) (hrn_lt n) K).trans (hC (rn n) (hrn_pos n) (hrn_lt n))
  have hS1 : S 1 ≤ C ^ 2 := le_of_tendsto_of_tendsto' hS_tend tendsto_const_nhds hS_le
  simpa [S] using hS1

/-- **Interior-Circle Radial-Limit Fourth-Order Odd-Tail Theorem**:
If `c : ℕ → ℝ` vanishes on even degrees, `∑ |c_m| < ∞`, and for every interior radius `0 < r < 1`
`(2 / π) * ∫_{[0, π/2]} ‖radialCircleDeriv c 4 r θ‖^2 ≤ C^2`, then for any odd `N` and `T ≥ 0`
satisfying `C^2 ≤ 14 * N^7 * T^2`, the infinite odd tail satisfies
`∑' k : ℕ, |c (k + N + 2)| ≤ T`. -/
theorem odd_tail_le_of_radial_fourth_deriv_bound {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {C : ℝ}
    (hC : ∀ r : ℝ, 0 < r → r < 1 →
      (2 / π) * (∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2) ≤ C ^ 2)
    {N : ℕ} (hoddN : Odd N) {T : ℝ} (hT : 0 ≤ T)
    (hcmp : C ^ 2 ≤ 14 * (N : ℝ) ^ 7 * T ^ 2) :
    (∑' k : ℕ, |c (k + N + 2)|) ≤ T := by
  refine odd_tail_le_of_weighted_sq_le (C := C) heven hsum 3 ?_ hoddN hT ?_
  · intro K
    simpa using sum_pow_eight_sq_le_of_radial_fourthDeriv_bound heven hsum hC K
  · convert hcmp using 1
    norm_num

/-! ## Complex Polynomial Euler Derivatives and Bivariate Complex Mehler Series -/

/-- Complex evaluation of a real polynomial `P : Polynomial ℝ` at `z : ℂ`. -/
def evalComplexPoly (P : Polynomial ℝ) (z : ℂ) : ℂ :=
  P.eval₂ (algebraMap ℝ ℂ) z

/-- `k`-th angular Euler derivative `(i z d/dz)^k P(z)` of `P : Polynomial ℝ` at `z : ℂ`. -/
def eulerPolyDeriv (P : Polynomial ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (P.natDegree + 1),
    (((m : ℂ) * Complex.I) ^ k * ((P.coeff m : ℝ) : ℂ)) * z ^ m

/-- Uniform unit-disk `ℓ¹` bound `∑_m m^k |P.coeff m|` on `eulerPolyDeriv P k z` (`‖z‖ ≤ 1`). -/
def eulerPolyDerivBound (P : Polynomial ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), (m : ℝ) ^ k * |P.coeff m|

lemma eulerPolyDerivBound_nonneg (P : Polynomial ℝ) (k : ℕ) :
    0 ≤ eulerPolyDerivBound P k :=
  Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (abs_nonneg _)

lemma eulerPolyDeriv_zero (P : Polynomial ℝ) (z : ℂ) :
    eulerPolyDeriv P 0 z = evalComplexPoly P z := by
  unfold eulerPolyDeriv evalComplexPoly
  rw [Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

lemma tsum_complex_poly_coeff_mul_pow (Q : Polynomial ℝ) (z : ℂ) :
    (∑' n : ℕ, ((Q.coeff n : ℝ) : ℂ) * z ^ n) = evalComplexPoly Q z := by
  rw [tsum_eq_sum (s := Finset.range (Q.natDegree + 1))]
  · unfold evalComplexPoly
    rw [Polynomial.eval₂_eq_sum_range]
    rfl
  · intro n hn
    have hlt : Q.natDegree < n := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

lemma norm_evalComplexPoly_le_of_coeff_zero {P : Polynomial ℝ}
    (hP0 : P.coeff 0 = 0) (hP1 : polyL1Norm P ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖evalComplexPoly P z‖ ≤ ‖z‖ := by
  rw [← eulerPolyDeriv_zero]
  unfold eulerPolyDeriv
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ m ∈ Finset.range (P.natDegree + 1),
        ‖(((m : ℂ) * Complex.I) ^ 0 * ((P.coeff m : ℝ) : ℂ)) * z ^ m‖)
        ≤ ∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m| * ‖z‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [pow_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp [hP0]
          · have hsplit : ‖z‖ ^ m = ‖z‖ ^ (m - 1) * ‖z‖ := by
              rw [← pow_succ, Nat.sub_add_cancel hm]
            rw [hsplit, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    _ = (∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m|) * ‖z‖ := by rw [Finset.sum_mul]
    _ = polyL1Norm P * ‖z‖ := by
          rw [polyL1Norm_eq_sum_range (Nat.lt_succ_self P.natDegree)]
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hP1 (norm_nonneg z)
    _ = ‖z‖ := one_mul _

lemma norm_eulerPolyDeriv_le (P : Polynomial ℝ) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖eulerPolyDeriv P k z‖ ≤ eulerPolyDerivBound P k := by
  unfold eulerPolyDeriv eulerPolyDerivBound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hI : ‖((m : ℂ) * Complex.I) ^ k‖ = (m : ℝ) ^ k := by
    rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  rw [norm_mul, norm_mul, hI, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (abs_nonneg _))
    (pow_le_one₀ (norm_nonneg z) hz)

lemma hasDerivAt_eulerPolyDeriv (P : Polynomial ℝ) (k : ℕ) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => eulerPolyDeriv P k ((r : ℂ) * circleExp t))
      (eulerPolyDeriv P (k + 1) ((r : ℂ) * circleExp θ)) θ := by
  unfold eulerPolyDeriv
  have hrew : (fun t : ℝ =>
      ∑ m ∈ Finset.range (P.natDegree + 1),
        (((m : ℂ) * Complex.I) ^ k * ((P.coeff m : ℝ) : ℂ)) * ((r : ℂ) * circleExp t) ^ m) =
      fun t : ℝ =>
        ∑ m ∈ Finset.range (P.natDegree + 1),
          ((((m : ℂ) * Complex.I) ^ k * ((P.coeff m : ℝ) : ℂ)) * (r : ℂ) ^ m) *
            (circleExp t) ^ m := by
    ext t
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]
    ring
  rw [hrew]
  convert HasDerivAt.fun_sum (u := Finset.range (P.natDegree + 1))
    (A := fun m t =>
      ((((m : ℂ) * Complex.I) ^ k * ((P.coeff m : ℝ) : ℂ)) * (r : ℂ) ^ m) *
        (circleExp t) ^ m)
    (fun m _ => (hasDerivAt_circleExp_pow m θ).const_mul
      ((((m : ℂ) * Complex.I) ^ k * ((P.coeff m : ℝ) : ℂ)) * (r : ℂ) ^ m)) using 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, pow_succ]
  ring

/-- `(p, s)`-th complex partial derivative of the scaled bivariate Mehler power series
`(π / 2) * ∑' (j, β), (hermiteSignCoeff Φ (j, β))^2 a^j b^{|β|}`. -/
def complexMehlerPartial {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (p s : ℕ) (a b : ℂ) : ℂ :=
  ((π / 2 : ℝ) : ℂ) * ∑' jb : ℕ × (Fin mAux → ℕ),
    (((jb.1.descFactorial p * (∑ r : Fin mAux, jb.2 r).descFactorial s : ℕ) : ℂ) *
      (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
      a ^ (jb.1 - p) * b ^ ((∑ r : Fin mAux, jb.2 r) - s)

lemma radialCircleSeries_multiGaussianPolyCoeff_eq {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    {P : Polynomial ℝ} (hP_l1 : polyL1Norm P ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    radialCircleSeries (multiGaussianPolyCoeff Φ P) r θ =
      complexMehlerPartial Φ 0 0
        (evalComplexPoly P ((r : ℂ) * circleExp θ)) (-((r : ℂ) * circleExp θ)) := by
  let z : ℂ := (r : ℂ) * circleExp θ
  have hz : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, norm_circleExp, mul_one]
    exact hr1
  let a : ℕ × (Fin mAux → ℕ) → ℝ := fun jb => (hermiteSignCoeff Φ jb) ^ 2
  let Q : ℕ × (Fin mAux → ℕ) → Polynomial ℝ :=
    fun jb => P ^ jb.1 * (-Polynomial.X) ^ (∑ j : Fin mAux, jb.2 j)
  have ha_nn : ∀ jb, 0 ≤ a jb := fun _ => sq_nonneg _
  have ha_sum : Summable a := summable_hermiteSignCoeff_sq hΦ
  have hnegX : polyL1Norm (-Polynomial.X : Polynomial ℝ) ≤ 1 := by
    have h : (-Polynomial.X : Polynomial ℝ) = Polynomial.monomial 1 (-1 : ℝ) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
    rw [h]; simpa using polyL1Norm_monomial 1 (-1 : ℝ)
  have hQ : ∀ jb, polyL1Norm (Q jb) ≤ 1 := fun jb => by
    dsimp [Q]
    calc
      polyL1Norm (P ^ jb.1 * (-Polynomial.X) ^ (∑ j : Fin mAux, jb.2 j))
          ≤ polyL1Norm (P ^ jb.1) * polyL1Norm ((-Polynomial.X : Polynomial ℝ) ^ _) :=
            polyL1Norm_mul_le _ _
      _ ≤ (polyL1Norm P) ^ jb.1 * (polyL1Norm (-Polynomial.X : Polynomial ℝ)) ^ _ :=
            mul_le_mul (polyL1Norm_pow_le P jb.1) (polyL1Norm_pow_le _ _)
              (polyL1Norm_nonneg _) (pow_nonneg (polyL1Norm_nonneg P) _)
      _ ≤ 1 ^ jb.1 * 1 ^ (∑ j : Fin mAux, jb.2 j) :=
            mul_le_mul (pow_le_pow_left₀ (polyL1Norm_nonneg P) hP_l1 _)
              (pow_le_pow_left₀ (polyL1Norm_nonneg _) hnegX _)
              (pow_nonneg (polyL1Norm_nonneg _) _) (by positivity)
      _ = 1 := by simp
  let g : (ℕ × (Fin mAux → ℕ)) × ℕ → ℝ := fun p => a p.1 * |(Q p.1).coeff p.2|
  have hg_nn : 0 ≤ g := fun p => mul_nonneg (ha_nn p.1) (abs_nonneg _)
  have hg_row : ∀ jb, Summable (fun n : ℕ => g (jb, n)) :=
    fun jb => (summable_abs_poly_coeff (Q jb)).mul_left (a jb)
  have hg_row_le : ∀ jb, (∑' n : ℕ, g (jb, n)) ≤ a jb := fun jb => by
    dsimp [g]
    rw [(summable_abs_poly_coeff (Q jb)).tsum_mul_left, tsum_abs_poly_coeff_eq_polyL1Norm]
    exact mul_le_of_le_one_right (ha_nn jb) (hQ jb)
  have hg_tot : Summable (fun jb => ∑' n : ℕ, g (jb, n)) :=
    Summable.of_nonneg_of_le (fun jb => tsum_nonneg fun n => hg_nn (jb, n)) hg_row_le ha_sum
  have hg_prod : Summable g := (summable_prod_of_nonneg hg_nn).mpr ⟨hg_row, hg_tot⟩
  have hg_swap : Summable (fun ni : ℕ × (ℕ × (Fin mAux → ℕ)) => g (ni.2, ni.1)) :=
    (Equiv.prodComm ℕ (ℕ × (Fin mAux → ℕ))).summable_iff.mpr hg_prod
  have hg_col : ∀ n : ℕ, Summable (fun jb => g (jb, n)) :=
    fun n => ((summable_prod_of_nonneg fun ni => hg_nn (ni.2, ni.1)).mp hg_swap).1 n
  have hg_col_tot : Summable (fun n : ℕ => ∑' jb, g (jb, n)) :=
    ((summable_prod_of_nonneg fun ni => hg_nn (ni.2, ni.1)).mp hg_swap).2
  have hcol_real : ∀ n : ℕ, Summable (fun jb => a jb * (Q jb).coeff n) := fun n =>
    Summable.of_norm_bounded (g := fun jb => g (jb, n)) (hg_col n) fun jb => by
      rw [Real.norm_eq_abs]; dsimp [g]; rw [abs_mul, abs_of_nonneg (ha_nn jb)]
  let fz : (ℕ × (Fin mAux → ℕ)) → ℕ → ℂ :=
    fun jb n => ((a jb * (Q jb).coeff n : ℝ) : ℂ) * z ^ n
  have hfz_le : ∀ jb n, ‖fz jb n‖ ≤ g (jb, n) := fun jb n => by
    dsimp [fz, g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn jb), norm_pow]
    exact mul_le_of_le_one_right (mul_nonneg (ha_nn jb) (abs_nonneg _))
      (pow_le_one₀ (norm_nonneg z) hz)
  have hfz_prod : Summable (Function.uncurry fz) :=
    Summable.of_norm_bounded hg_prod fun p => hfz_le p.1 p.2
  have hfz_row : ∀ jb, Summable (fun n : ℕ => fz jb n) :=
    fun jb => Summable.of_norm_bounded (hg_row jb) (hfz_le jb)
  have hfz_col : ∀ n : ℕ, Summable (fun jb => fz jb n) :=
    fun n => Summable.of_norm_bounded (hg_col n) (fun jb => hfz_le jb n)
  have hfz_col_tot : Summable (fun n : ℕ => ∑' jb, fz jb n) :=
    Summable.of_norm_bounded hg_col_tot fun n =>
      (norm_tsum_le_tsum_norm (hfz_col n).norm).trans
        ((hfz_col n).norm.tsum_le_tsum (fun jb => hfz_le jb n) (hg_col n))
  have hrad_rew : radialCircleSeries (multiGaussianPolyCoeff Φ P) r θ =
      ∑' n : ℕ, ((π / 2 : ℝ) : ℂ) * ∑' jb, fz jb n := by
    unfold radialCircleSeries radialCircleDeriv multiGaussianPolyCoeff
    refine tsum_congr fun n => ?_
    have h1 : (((n : ℂ) * Complex.I) ^ 0 *
        ((((π / 2) * ∑' jb, a jb * (Q jb).coeff n) * r ^ n : ℝ) : ℂ)) * (circleExp θ) ^ n =
        ((π / 2 : ℝ) : ℂ) * (((∑' jb, a jb * (Q jb).coeff n : ℝ) : ℂ) * z ^ n) := by
      dsimp [z]
      push_cast
      rw [mul_pow]
      ring
    rw [h1]
    congr 1
    have hof : (((∑' jb, a jb * (Q jb).coeff n : ℝ) : ℂ)) =
        ∑' jb, ((a jb * (Q jb).coeff n : ℝ) : ℂ) :=
      Complex.ofRealCLM.map_tsum (hcol_real n)
    have hcol_c : Summable (fun jb => ((a jb * (Q jb).coeff n : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable (hcol_real n)
    rw [hof, ← hcol_c.tsum_mul_right (z ^ n)]
  rw [hrad_rew, hfz_col_tot.tsum_mul_left, hfz_prod.tsum_comm' hfz_row hfz_col]
  unfold complexMehlerPartial
  congr 1
  refine tsum_congr fun jb => ?_
  have hrow_eq : (∑' n : ℕ, fz jb n) = ((a jb : ℝ) : ℂ) * evalComplexPoly (Q jb) z := by
    have hpoly : Summable (fun n : ℕ => (((Q jb).coeff n : ℝ) : ℂ) * z ^ n) :=
      Summable.of_norm_bounded (summable_abs_poly_coeff (Q jb)) fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    have hfg : (fun n : ℕ => fz jb n) =
        fun n : ℕ => ((a jb : ℝ) : ℂ) * ((((Q jb).coeff n : ℝ) : ℂ) * z ^ n) := by
      ext n; dsimp [fz]; push_cast; ring
    rw [hfg, hpoly.tsum_mul_left, tsum_complex_poly_coeff_mul_pow]
  rw [hrow_eq]
  dsimp [a, Q, evalComplexPoly, z]
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X,
    mul_assoc]

private lemma descFactorial_mul_pow_sub_bounded (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ((m.descFactorial k : ℕ) : ℝ) * r ^ (m - k) ≤ M := by
  have hgeom : Summable (fun m : ℕ => (m : ℝ) ^ k * r ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  refine ⟨r⁻¹ ^ k * ∑' m : ℕ, (m : ℝ) ^ k * r ^ m,
    mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity), fun m => ?_⟩
  by_cases hlt : m < k
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  · have hkm : k ≤ m := Nat.not_lt.mp hlt
    have hpow : r ^ (m - k) = r⁻¹ ^ k * r ^ m := by
      have hsplit : r ^ m = r ^ k * r ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hr0), one_pow, one_mul]
    have hdesc : ((m.descFactorial k : ℕ) : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow m k
    calc
      ((m.descFactorial k : ℕ) : ℝ) * r ^ (m - k)
          ≤ (m : ℝ) ^ k * r ^ (m - k) :=
            mul_le_mul_of_nonneg_right hdesc (pow_nonneg (le_of_lt hr0) _)
      _ = r⁻¹ ^ k * ((m : ℝ) ^ k * r ^ m) := by rw [hpow]; ring
      _ ≤ r⁻¹ ^ k * ∑' n : ℕ, (n : ℝ) ^ k * r ^ n :=
            mul_le_mul_of_nonneg_left
              (hgeom.le_tsum m fun _ _ => by positivity) (by positivity)

lemma summable_complexMehlerPartial_term {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p s : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a b : ℂ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    Summable (fun jb : ℕ × (Fin mAux → ℕ) =>
      (((jb.1.descFactorial p * (∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℂ) *
        (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
        a ^ (jb.1 - p) * b ^ ((∑ j : Fin mAux, jb.2 j) - s)) := by
  rcases descFactorial_mul_pow_sub_bounded p hr0 hr1 with ⟨Mp, hMp, hbp⟩
  rcases descFactorial_mul_pow_sub_bounded s hr0 hr1 with ⟨Ms, hMs, hbs⟩
  refine Summable.of_norm_bounded
    (g := fun jb => (Mp * Ms) * (hermiteSignCoeff Φ jb) ^ 2)
    ((summable_hermiteSignCoeff_sq hΦ).mul_left (Mp * Ms)) fun jb => ?_
  have hc : ‖(((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)‖ = (hermiteSignCoeff Φ jb) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc, norm_pow, norm_pow, Nat.cast_mul]
  have h1 : ((jb.1.descFactorial p : ℕ) : ℝ) * ‖a‖ ^ (jb.1 - p) ≤ Mp :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha _)
      (Nat.cast_nonneg _)).trans (hbp jb.1)
  have h2 : (((∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℝ) *
      ‖b‖ ^ ((∑ j : Fin mAux, jb.2 j) - s) ≤ Ms :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb _)
      (Nat.cast_nonneg _)).trans (hbs _)
  calc
    ((jb.1.descFactorial p : ℕ) : ℝ) * (((∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℝ) *
        (hermiteSignCoeff Φ jb) ^ 2 * ‖a‖ ^ (jb.1 - p) * ‖b‖ ^ ((∑ j : Fin mAux, jb.2 j) - s)
        = ((((jb.1.descFactorial p : ℕ) : ℝ) * ‖a‖ ^ (jb.1 - p)) *
            ((((∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℝ) *
              ‖b‖ ^ ((∑ j : Fin mAux, jb.2 j) - s))) * (hermiteSignCoeff Φ jb) ^ 2 := by ring
    _ ≤ (Mp * Ms) * (hermiteSignCoeff Φ jb) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) hMp) (sq_nonneg _)

private lemma hasDerivAt_pow_sub_one {u : ℝ → ℂ} {u' : ℂ} {θ : ℝ}
    (hu : HasDerivAt u u' θ) (m : ℕ) :
    HasDerivAt (fun t : ℝ => (u t) ^ m) (((m : ℂ) * (u θ) ^ (m - 1)) * u') θ := by
  induction m with
  | zero => simpa using hasDerivAt_const θ (1 : ℂ)
  | succ k ih =>
      rcases k with _ | k
      · simpa using hu
      · have hprod := ih.mul hu
        have hfn : ((fun t : ℝ => (u t) ^ (k + 1)) * u) = fun t : ℝ => (u t) ^ (k + 2) := by
          ext t; simp [pow_succ]
        rw [hfn] at hprod
        convert hprod using 1
        simp only [Nat.add_sub_cancel]
        push_cast
        rw [pow_succ]
        ring

/-- Bivariate chain rule for `t ↦ complexMehlerPartial Φ p s (a t) (b t)` along any curves
`a, b : ℝ → ℂ` strictly inside the unit bidisk (`‖a t‖ ≤ r < 1`, `‖b t‖ ≤ r < 1`) with bounded
derivatives. -/
theorem hasDerivAt_complexMehlerPartial_comp {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p s : ℕ) {r A B : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a a' b b' : ℝ → ℂ}
    (ha_bd : ∀ t, ‖a t‖ ≤ r) (hb_bd : ∀ t, ‖b t‖ ≤ r)
    (ha_deriv : ∀ t, HasDerivAt a (a' t) t) (hb_deriv : ∀ t, HasDerivAt b (b' t) t)
    (ha'_bd : ∀ t, ‖a' t‖ ≤ A) (hb'_bd : ∀ t, ‖b' t‖ ≤ B)
    (θ : ℝ) :
    HasDerivAt (fun t : ℝ => complexMehlerPartial Φ p s (a t) (b t))
      (a' θ * complexMehlerPartial Φ (p + 1) s (a θ) (b θ) +
        b' θ * complexMehlerPartial Φ p (s + 1) (a θ) (b θ)) θ := by
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (ha'_bd 0)
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb'_bd 0)
  rcases descFactorial_mul_pow_sub_bounded p hr0 hr1 with ⟨Mp, hMp, hbp⟩
  rcases descFactorial_mul_pow_sub_bounded (p + 1) hr0 hr1 with ⟨Mp1, hMp1, hbp1⟩
  rcases descFactorial_mul_pow_sub_bounded s hr0 hr1 with ⟨Ms, hMs, hbs⟩
  rcases descFactorial_mul_pow_sub_bounded (s + 1) hr0 hr1 with ⟨Ms1, hMs1, hbs1⟩
  let term : ℕ → ℕ → (ℕ × (Fin mAux → ℕ)) → ℂ → ℂ → ℂ := fun q w jb z₁ z₂ =>
    (((jb.1.descFactorial q * (∑ j : Fin mAux, jb.2 j).descFactorial w : ℕ) : ℂ) *
      (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
      z₁ ^ (jb.1 - q) * z₂ ^ ((∑ j : Fin mAux, jb.2 j) - w)
  let f : (ℕ × (Fin mAux → ℕ)) → ℝ → ℂ := fun jb t => term p s jb (a t) (b t)
  let f' : (ℕ × (Fin mAux → ℕ)) → ℝ → ℂ := fun jb t =>
    a' t * term (p + 1) s jb (a t) (b t) + b' t * term p (s + 1) jb (a t) (b t)
  have hf_deriv : ∀ jb t, HasDerivAt (f jb) (f' jb t) t := by
    intro jb t
    let d : ℕ := ∑ j : Fin mAux, jb.2 j
    have hda := hasDerivAt_pow_sub_one (ha_deriv t) (jb.1 - p)
    have hdb := hasDerivAt_pow_sub_one (hb_deriv t) (d - s)
    have hprod := (hda.mul hdb).const_mul
      (((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
        (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ))
    have hrew : (fun y : ℝ =>
        (((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
          (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
          ((fun τ : ℝ => (a τ) ^ (jb.1 - p)) * fun τ : ℝ => (b τ) ^ (d - s)) y) = f jb := by
      ext τ; dsimp [f, term, d]; ring
    rw [hrew] at hprod
    convert hprod using 1
    dsimp only [f', term]
    change _ =
      (((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
        (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
        ((((jb.1 - p : ℕ) : ℂ) * (a t) ^ (jb.1 - p - 1) * a' t) * (b t) ^ (d - s) +
          (a t) ^ (jb.1 - p) * (((d - s : ℕ) : ℂ) * (b t) ^ (d - s - 1) * b' t))
    have hdesc_p : jb.1.descFactorial (p + 1) = (jb.1 - p) * jb.1.descFactorial p :=
      Nat.descFactorial_succ jb.1 p
    have hdesc_s : d.descFactorial (s + 1) = (d - s) * d.descFactorial s :=
      Nat.descFactorial_succ d s
    have hd_eq : (∑ j : Fin mAux, jb.2 j) = d := rfl
    rw [hd_eq, Nat.sub_sub jb.1 p 1, Nat.sub_sub d s 1, hdesc_p, hdesc_s]
    push_cast
    ring
  let u : (ℕ × (Fin mAux → ℕ)) → ℝ :=
    fun jb => (A * Mp1 * Ms + B * Mp * Ms1) * (hermiteSignCoeff Φ jb) ^ 2
  have hu_sum : Summable u := (summable_hermiteSignCoeff_sq hΦ).mul_left _
  have hf'_bd : ∀ jb t, ‖f' jb t‖ ≤ u jb := by
    intro jb t
    have hc : ‖(((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)‖ = (hermiteSignCoeff Φ jb) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖a' t * term (p + 1) s jb (a t) (b t) + b' t * term p (s + 1) jb (a t) (b t)‖ ≤
      (A * Mp1 * Ms + B * Mp * Ms1) * (hermiteSignCoeff Φ jb) ^ 2
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖a' t * term (p + 1) s jb (a t) (b t)‖ ≤
        (A * Mp1 * Ms) * (hermiteSignCoeff Φ jb) ^ 2 := by
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc, norm_pow, norm_pow,
        Nat.cast_mul]
      have hp1 : ((jb.1.descFactorial (p + 1) : ℕ) : ℝ) * ‖a t‖ ^ (jb.1 - (p + 1)) ≤ Mp1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha_bd t) _)
          (Nat.cast_nonneg _)).trans (hbp1 jb.1)
      have hs0 : (((∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℝ) *
          ‖b t‖ ^ ((∑ j : Fin mAux, jb.2 j) - s) ≤ Ms :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb_bd t) _)
          (Nat.cast_nonneg _)).trans (hbs _)
      calc
        ‖a' t‖ * (((jb.1.descFactorial (p + 1) : ℕ) : ℝ) *
            (((∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℝ) *
            (hermiteSignCoeff Φ jb) ^ 2 *
            ‖a t‖ ^ (jb.1 - (p + 1)) * ‖b t‖ ^ ((∑ j : Fin mAux, jb.2 j) - s))
            = (‖a' t‖ * ((((jb.1.descFactorial (p + 1) : ℕ) : ℝ) * ‖a t‖ ^ (jb.1 - (p + 1))) *
                ((((∑ j : Fin mAux, jb.2 j).descFactorial s : ℕ) : ℝ) *
                  ‖b t‖ ^ ((∑ j : Fin mAux, jb.2 j) - s)))) *
              (hermiteSignCoeff Φ jb) ^ 2 := by ring
        _ ≤ (A * (Mp1 * Ms)) * (hermiteSignCoeff Φ jb) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (ha'_bd t) (mul_le_mul hp1 hs0 (by positivity) hMp1)
                  (by positivity) hA) (sq_nonneg _)
        _ = (A * Mp1 * Ms) * (hermiteSignCoeff Φ jb) ^ 2 := by ring
    have h2 : ‖b' t * term p (s + 1) jb (a t) (b t)‖ ≤
        (B * Mp * Ms1) * (hermiteSignCoeff Φ jb) ^ 2 := by
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc, norm_pow, norm_pow,
        Nat.cast_mul]
      have hp0 : ((jb.1.descFactorial p : ℕ) : ℝ) * ‖a t‖ ^ (jb.1 - p) ≤ Mp :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha_bd t) _)
          (Nat.cast_nonneg _)).trans (hbp jb.1)
      have hs1 : (((∑ j : Fin mAux, jb.2 j).descFactorial (s + 1) : ℕ) : ℝ) *
          ‖b t‖ ^ ((∑ j : Fin mAux, jb.2 j) - (s + 1)) ≤ Ms1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb_bd t) _)
          (Nat.cast_nonneg _)).trans (hbs1 _)
      calc
        ‖b' t‖ * (((jb.1.descFactorial p : ℕ) : ℝ) *
            (((∑ j : Fin mAux, jb.2 j).descFactorial (s + 1) : ℕ) : ℝ) *
            (hermiteSignCoeff Φ jb) ^ 2 *
            ‖a t‖ ^ (jb.1 - p) * ‖b t‖ ^ ((∑ j : Fin mAux, jb.2 j) - (s + 1)))
            = (‖b' t‖ * ((((jb.1.descFactorial p : ℕ) : ℝ) * ‖a t‖ ^ (jb.1 - p)) *
                ((((∑ j : Fin mAux, jb.2 j).descFactorial (s + 1) : ℕ) : ℝ) *
                  ‖b t‖ ^ ((∑ j : Fin mAux, jb.2 j) - (s + 1))))) *
              (hermiteSignCoeff Φ jb) ^ 2 := by ring
        _ ≤ (B * (Mp * Ms1)) * (hermiteSignCoeff Φ jb) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hb'_bd t) (mul_le_mul hp0 hs1 (by positivity) hMp)
                  (by positivity) hB) (sq_nonneg _)
        _ = (B * Mp * Ms1) * (hermiteSignCoeff Φ jb) ^ 2 := by ring
    linarith
  have hsum0 : Summable (fun jb => f jb θ) :=
    summable_complexMehlerPartial_term hΦ p s hr0 hr1 (ha_bd θ) (hb_bd θ)
  have htsum_deriv := (hasDerivAt_tsum hu_sum hf_deriv hf'_bd hsum0 θ).const_mul ((π / 2 : ℝ) : ℂ)
  have hs1 : Summable (fun jb => term (p + 1) s jb (a θ) (b θ)) :=
    summable_complexMehlerPartial_term hΦ (p + 1) s hr0 hr1 (ha_bd θ) (hb_bd θ)
  have hs2 : Summable (fun jb => term p (s + 1) jb (a θ) (b θ)) :=
    summable_complexMehlerPartial_term hΦ p (s + 1) hr0 hr1 (ha_bd θ) (hb_bd θ)
  have hfn_eq :
      (fun y : ℝ => ((π / 2 : ℝ) : ℂ) * ∑' n, f n y) =
        fun t : ℝ => complexMehlerPartial Φ p s (a t) (b t) := rfl
  rw [hfn_eq] at htsum_deriv
  convert htsum_deriv using 1
  have hrew_tsum :
      (∑' jb : ℕ × (Fin mAux → ℕ), f' jb θ) =
        a' θ * (∑' jb, term (p + 1) s jb (a θ) (b θ)) +
          b' θ * (∑' jb, term p (s + 1) jb (a θ) (b θ)) := by
    dsimp only [f']
    rw [(hs1.mul_left (a' θ)).tsum_add (hs2.mul_left (b' θ)), hs1.tsum_mul_left, hs2.tsum_mul_left]
  rw [hrew_tsum]
  unfold complexMehlerPartial
  change a' θ * (((π / 2 : ℝ) : ℂ) * ∑' jb, term (p + 1) s jb (a θ) (b θ)) +
      b' θ * (((π / 2 : ℝ) : ℂ) * ∑' jb, term p (s + 1) jb (a θ) (b θ)) = _
  ring

/-- Exact 14-term fourth-order bivariate Euler Faà di Bruno majorant combinator for
`‖radialCircleDeriv (multiGaussianPolyCoeff Φ P) 4 r θ‖`. -/
def mehlerFourthDerivMajorant (A₁ A₂ A₃ A₄ : ℝ) (M : ℕ → ℕ → ℝ) : ℝ :=
  A₄ * M 1 0 + M 0 1 +
  (4 * A₁ * A₃ + 3 * A₂ ^ 2) * M 2 0 +
  (4 * A₃ + 6 * A₂ + 4 * A₁) * M 1 1 +
  7 * M 0 2 +
  (6 * A₁ ^ 2 * A₂) * M 3 0 +
  (12 * A₁ * A₂ + 6 * A₁ ^ 2) * M 2 1 +
  (6 * A₂ + 12 * A₁) * M 1 2 +
  6 * M 0 3 +
  (A₁ ^ 4) * M 4 0 +
  (4 * A₁ ^ 3) * M 3 1 +
  (6 * A₁ ^ 2) * M 2 2 +
  (4 * A₁) * M 1 3 +
  M 0 4

/-- **Fourth-Order Bivariate Euler Chain-Rule Bound on Interior Circles**:
For any measurable `Φ`, any `P : Polynomial ℝ` with `P.coeff 0 = 0` and `polyL1Norm P ≤ 1`,
any radius `0 < r < 1`, Euler derivative bounds `eulerPolyDerivBound P k ≤ A_k` (`k = 1..4`),
and pointwise partial-derivative bounds `M p s` at `z = r * circleExp θ`,
`‖radialCircleDeriv (multiGaussianPolyCoeff Φ P) 4 r θ‖ ≤ mehlerFourthDerivMajorant A₁ A₂ A₃ A₄ M`. -/
theorem norm_radialCircleDeriv_four_mehler_le {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) {P : Polynomial ℝ}
    (hP0 : P.coeff 0 = 0) (hP1 : polyL1Norm P ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    {A₁ A₂ A₃ A₄ : ℝ}
    (hA₁ : eulerPolyDerivBound P 1 ≤ A₁)
    (hA₂ : eulerPolyDerivBound P 2 ≤ A₂)
    (hA₃ : eulerPolyDerivBound P 3 ≤ A₃)
    (hA₄ : eulerPolyDerivBound P 4 ≤ A₄)
    {M : ℕ → ℕ → ℝ}
    (hM : ∀ p s : ℕ, 1 ≤ p + s → p + s ≤ 4 →
      ‖complexMehlerPartial Φ p s
        (evalComplexPoly P ((r : ℂ) * circleExp θ)) (-((r : ℂ) * circleExp θ))‖ ≤ M p s) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff Φ P) 4 r θ‖ ≤
      mehlerFourthDerivMajorant A₁ A₂ A₃ A₄ M := by
  have hA₁_nn : 0 ≤ A₁ := (eulerPolyDerivBound_nonneg P 1).trans hA₁
  have hA₂_nn : 0 ≤ A₂ := (eulerPolyDerivBound_nonneg P 2).trans hA₂
  have hA₃_nn : 0 ≤ A₃ := (eulerPolyDerivBound_nonneg P 3).trans hA₃
  have hA₄_nn : 0 ≤ A₄ := (eulerPolyDerivBound_nonneg P 4).trans hA₄
  let a : ℕ → ℝ → ℂ := fun k t => eulerPolyDeriv P k ((r : ℂ) * circleExp t)
  let b : ℕ → ℝ → ℂ := fun k t => Complex.I ^ k * (-((r : ℂ) * circleExp t))
  have hz_norm : ∀ t : ℝ, ‖(r : ℂ) * circleExp t‖ = r := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_circleExp, mul_one]
  have ha0_eq : ∀ t : ℝ, a 0 t = evalComplexPoly P ((r : ℂ) * circleExp t) :=
    fun t => eulerPolyDeriv_zero P _
  have ha0_bd : ∀ t : ℝ, ‖a 0 t‖ ≤ r := fun t => by
    rw [ha0_eq t]
    exact (norm_evalComplexPoly_le_of_coeff_zero hP0 hP1
      (by rw [hz_norm t]; exact le_of_lt hr1)).trans (le_of_eq (hz_norm t))
  have hb_norm : ∀ k t, ‖b k t‖ = r := fun k t => by
    dsimp [b]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_neg, hz_norm t]
  have hb0_bd : ∀ t : ℝ, ‖b 0 t‖ ≤ r := fun t => le_of_eq (hb_norm 0 t)
  have hb_le_one : ∀ k t, ‖b k t‖ ≤ 1 := fun k t => by rw [hb_norm k t]; exact le_of_lt hr1
  have ha_le : ∀ k t, ‖a k t‖ ≤ eulerPolyDerivBound P k := fun k t =>
    norm_eulerPolyDeriv_le P k (by rw [hz_norm t]; exact le_of_lt hr1)
  have hda : ∀ k t, HasDerivAt (a k) (a (k + 1) t) t :=
    fun k t => hasDerivAt_eulerPolyDeriv P k r t
  have hdb : ∀ k t, HasDerivAt (b k) (b (k + 1) t) t := by
    intro k t
    have hrew : b k = fun τ : ℝ => (-(Complex.I ^ k * (r : ℂ))) * (circleExp τ) ^ 1 := by
      ext τ; dsimp [b]; ring
    rw [hrew]
    convert (hasDerivAt_circleExp_pow 1 t).const_mul (-(Complex.I ^ k * (r : ℂ))) using 1
    dsimp [b]
    rw [pow_succ]
    ring
  let Mf : ℕ → ℕ → ℝ → ℂ := fun p s t => complexMehlerPartial Φ p s (a 0 t) (b 0 t)
  have hdM : ∀ p s t,
      HasDerivAt (Mf p s) (a 1 t * Mf (p + 1) s t + b 1 t * Mf p (s + 1) t) t :=
    fun p s t => hasDerivAt_complexMehlerPartial_comp hΦ p s hr0 hr1
      ha0_bd hb0_bd (hda 0) (hdb 0) (fun τ => (ha_le 1 τ).trans hA₁) (hb_le_one 1) t
  let F₀ : ℝ → ℂ := fun t => Mf 0 0 t
  let F₁ : ℝ → ℂ := fun t => a 1 t * Mf 1 0 t + b 1 t * Mf 0 1 t
  let F₂ : ℝ → ℂ := fun t =>
    a 2 t * Mf 1 0 t + b 2 t * Mf 0 1 t +
    (a 1 t) ^ 2 * Mf 2 0 t + (2 * a 1 t * b 1 t) * Mf 1 1 t + (b 1 t) ^ 2 * Mf 0 2 t
  let F₃ : ℝ → ℂ := fun t =>
    a 3 t * Mf 1 0 t + b 3 t * Mf 0 1 t +
    (3 * a 1 t * a 2 t) * Mf 2 0 t +
    (3 * (a 2 t * b 1 t + a 1 t * b 2 t)) * Mf 1 1 t +
    (3 * b 1 t * b 2 t) * Mf 0 2 t +
    (a 1 t) ^ 3 * Mf 3 0 t +
    (3 * (a 1 t) ^ 2 * b 1 t) * Mf 2 1 t +
    (3 * a 1 t * (b 1 t) ^ 2) * Mf 1 2 t +
    (b 1 t) ^ 3 * Mf 0 3 t
  let F₄ : ℝ → ℂ := fun t =>
    a 4 t * Mf 1 0 t + b 4 t * Mf 0 1 t +
    (4 * a 1 t * a 3 t + 3 * (a 2 t) ^ 2) * Mf 2 0 t +
    (4 * a 3 t * b 1 t + 6 * a 2 t * b 2 t + 4 * a 1 t * b 3 t) * Mf 1 1 t +
    (4 * b 1 t * b 3 t + 3 * (b 2 t) ^ 2) * Mf 0 2 t +
    (6 * (a 1 t) ^ 2 * a 2 t) * Mf 3 0 t +
    (12 * a 1 t * a 2 t * b 1 t + 6 * (a 1 t) ^ 2 * b 2 t) * Mf 2 1 t +
    (6 * a 2 t * (b 1 t) ^ 2 + 12 * a 1 t * b 1 t * b 2 t) * Mf 1 2 t +
    (6 * (b 1 t) ^ 2 * b 2 t) * Mf 0 3 t +
    (a 1 t) ^ 4 * Mf 4 0 t +
    (4 * (a 1 t) ^ 3 * b 1 t) * Mf 3 1 t +
    (6 * (a 1 t) ^ 2 * (b 1 t) ^ 2) * Mf 2 2 t +
    (4 * a 1 t * (b 1 t) ^ 3) * Mf 1 3 t +
    (b 1 t) ^ 4 * Mf 0 4 t
  have hdF₀ : ∀ t, HasDerivAt F₀ (F₁ t) t := fun t => hdM 0 0 t
  have hdF₁ : ∀ t, HasDerivAt F₁ (F₂ t) t := by
    intro t
    convert ((hda 1 t).mul (hdM 1 0 t)).add ((hdb 1 t).mul (hdM 0 1 t)) using 1
    dsimp [F₂]; ring
  have hdF₂ : ∀ t, HasDerivAt F₂ (F₃ t) t := by
    intro t
    have h1 := (hda 2 t).mul (hdM 1 0 t)
    have h2 := (hdb 2 t).mul (hdM 0 1 t)
    have h3 := ((hda 1 t).pow 2).mul (hdM 2 0 t)
    have h4 := (((hda 1 t).const_mul 2).mul (hdb 1 t)).mul (hdM 1 1 t)
    have h5 := ((hdb 1 t).pow 2).mul (hdM 0 2 t)
    convert (((h1.add h2).add h3).add h4).add h5 using 1
    dsimp [F₃]; ring
  have hdF₃ : ∀ t, HasDerivAt F₃ (F₄ t) t := by
    intro t
    have h1 := (hda 3 t).mul (hdM 1 0 t)
    have h2 := (hdb 3 t).mul (hdM 0 1 t)
    have h3 := (((hda 1 t).const_mul 3).mul (hda 2 t)).mul (hdM 2 0 t)
    have h4 := ((((hda 2 t).mul (hdb 1 t)).add ((hda 1 t).mul (hdb 2 t))).const_mul 3).mul
      (hdM 1 1 t)
    have h5 := (((hdb 1 t).const_mul 3).mul (hdb 2 t)).mul (hdM 0 2 t)
    have h6 := ((hda 1 t).pow 3).mul (hdM 3 0 t)
    have h7 := ((((hda 1 t).pow 2).const_mul 3).mul (hdb 1 t)).mul (hdM 2 1 t)
    have h8 := (((hda 1 t).const_mul 3).mul ((hdb 1 t).pow 2)).mul (hdM 1 2 t)
    have h9 := ((hdb 1 t).pow 3).mul (hdM 0 3 t)
    convert ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9) using 1
    dsimp [F₄]; ring
  let c : ℕ → ℝ := multiGaussianPolyCoeff Φ P
  have hc_sum : Summable (fun n : ℕ => |c n|) :=
    (summable_and_tsum_multiGaussianPolyCoeff hΦ hP1).1
  have heq0 : radialCircleDeriv c 0 r = F₀ := by
    ext t
    have heq := radialCircleSeries_multiGaussianPolyCoeff_eq hΦ hP1 (le_of_lt hr0) (le_of_lt hr1) t
    dsimp [radialCircleSeries, F₀, Mf, c] at heq ⊢
    simpa [ha0_eq t, b] using heq
  have heq1 : radialCircleDeriv c 1 r = F₁ := by
    ext t
    have hl := hasDerivAt_radialCircleDeriv hc_sum 0 (le_of_lt hr0) hr1 t
    rw [heq0] at hl
    exact hl.unique (hdF₀ t)
  have heq2 : radialCircleDeriv c 2 r = F₂ := by
    ext t
    have hl := hasDerivAt_radialCircleDeriv hc_sum 1 (le_of_lt hr0) hr1 t
    rw [heq1] at hl
    exact hl.unique (hdF₁ t)
  have heq3 : radialCircleDeriv c 3 r = F₃ := by
    ext t
    have hl := hasDerivAt_radialCircleDeriv hc_sum 2 (le_of_lt hr0) hr1 t
    rw [heq2] at hl
    exact hl.unique (hdF₂ t)
  have heq4 : radialCircleDeriv c 4 r θ = F₄ θ := by
    have hl := hasDerivAt_radialCircleDeriv hc_sum 3 (le_of_lt hr0) hr1 θ
    rw [heq3] at hl
    exact hl.unique (hdF₃ θ)
  rw [heq4]
  have ha1 : ‖a 1 θ‖ ≤ A₁ := (ha_le 1 θ).trans hA₁
  have ha2 : ‖a 2 θ‖ ≤ A₂ := (ha_le 2 θ).trans hA₂
  have ha3 : ‖a 3 θ‖ ≤ A₃ := (ha_le 3 θ).trans hA₃
  have ha4 : ‖a 4 θ‖ ≤ A₄ := (ha_le 4 θ).trans hA₄
  have hb1 : ‖b 1 θ‖ ≤ 1 := hb_le_one 1 θ
  have hb2 : ‖b 2 θ‖ ≤ 1 := hb_le_one 2 θ
  have hb3 : ‖b 3 θ‖ ≤ 1 := hb_le_one 3 θ
  have hb4 : ‖b 4 θ‖ ≤ 1 := hb_le_one 4 θ
  have hMf_le : ∀ p s : ℕ, 1 ≤ p + s → p + s ≤ 4 → ‖Mf p s θ‖ ≤ M p s := by
    intro p s h1 h4
    dsimp [Mf]
    rw [ha0_eq θ]
    simpa [b] using hM p s h1 h4
  have hadd : ∀ {x y : ℂ} {X Y : ℝ}, ‖x‖ ≤ X → ‖y‖ ≤ Y → ‖x + y‖ ≤ X + Y :=
    fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have hmul : ∀ {x y : ℂ} {X Y : ℝ}, ‖x‖ ≤ X → ‖y‖ ≤ Y → ‖x * y‖ ≤ X * Y := by
    intro x y X Y hx hy
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx)
  have hpow : ∀ {x : ℂ} {X : ℝ} (k : ℕ), ‖x‖ ≤ X → ‖x ^ k‖ ≤ X ^ k := by
    intro x X k hx; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg x) hx k
  have hc3 : ‖(3 : ℂ)‖ ≤ (3 : ℝ) := by norm_num
  have hc4 : ‖(4 : ℂ)‖ ≤ (4 : ℝ) := by norm_num
  have hc6 : ‖(6 : ℂ)‖ ≤ (6 : ℝ) := by norm_num
  have hc12 : ‖(12 : ℂ)‖ ≤ (12 : ℝ) := by norm_num
  have ht1 : ‖a 4 θ * Mf 1 0 θ‖ ≤ A₄ * M 1 0 :=
    hmul ha4 (hMf_le 1 0 (by omega) (by omega))
  have ht2 : ‖b 4 θ * Mf 0 1 θ‖ ≤ M 0 1 := by
    simpa using hmul hb4 (hMf_le 0 1 (by omega) (by omega))
  have ht3 : ‖(4 * a 1 θ * a 3 θ + 3 * (a 2 θ) ^ 2) * Mf 2 0 θ‖ ≤
      (4 * A₁ * A₃ + 3 * A₂ ^ 2) * M 2 0 :=
    hmul (hadd (hmul (hmul hc4 ha1) ha3) (hmul hc3 (hpow 2 ha2)))
      (hMf_le 2 0 (by omega) (by omega))
  have ht4 : ‖(4 * a 3 θ * b 1 θ + 6 * a 2 θ * b 2 θ + 4 * a 1 θ * b 3 θ) * Mf 1 1 θ‖ ≤
      (4 * A₃ + 6 * A₂ + 4 * A₁) * M 1 1 := by
    have p1 : ‖4 * a 3 θ * b 1 θ‖ ≤ 4 * A₃ := by simpa using hmul (hmul hc4 ha3) hb1
    have p2 : ‖6 * a 2 θ * b 2 θ‖ ≤ 6 * A₂ := by simpa using hmul (hmul hc6 ha2) hb2
    have p3 : ‖4 * a 1 θ * b 3 θ‖ ≤ 4 * A₁ := by simpa using hmul (hmul hc4 ha1) hb3
    exact hmul (hadd (hadd p1 p2) p3) (hMf_le 1 1 (by omega) (by omega))
  have ht5 : ‖(4 * b 1 θ * b 3 θ + 3 * (b 2 θ) ^ 2) * Mf 0 2 θ‖ ≤ 7 * M 0 2 := by
    have p1 : ‖4 * b 1 θ * b 3 θ‖ ≤ 4 := by simpa using hmul (hmul hc4 hb1) hb3
    have p2 : ‖3 * (b 2 θ) ^ 2‖ ≤ 3 := by simpa using hmul hc3 (hpow 2 hb2)
    have p12 : ‖4 * b 1 θ * b 3 θ + 3 * (b 2 θ) ^ 2‖ ≤ 7 := by linarith [hadd p1 p2]
    exact hmul p12 (hMf_le 0 2 (by omega) (by omega))
  have ht6 : ‖(6 * (a 1 θ) ^ 2 * a 2 θ) * Mf 3 0 θ‖ ≤ (6 * A₁ ^ 2 * A₂) * M 3 0 :=
    hmul (hmul (hmul hc6 (hpow 2 ha1)) ha2) (hMf_le 3 0 (by omega) (by omega))
  have ht7 : ‖(12 * a 1 θ * a 2 θ * b 1 θ + 6 * (a 1 θ) ^ 2 * b 2 θ) * Mf 2 1 θ‖ ≤
      (12 * A₁ * A₂ + 6 * A₁ ^ 2) * M 2 1 := by
    have p1 : ‖12 * a 1 θ * a 2 θ * b 1 θ‖ ≤ 12 * A₁ * A₂ := by
      simpa using hmul (hmul (hmul hc12 ha1) ha2) hb1
    have p2 : ‖6 * (a 1 θ) ^ 2 * b 2 θ‖ ≤ 6 * A₁ ^ 2 := by
      simpa using hmul (hmul hc6 (hpow 2 ha1)) hb2
    exact hmul (hadd p1 p2) (hMf_le 2 1 (by omega) (by omega))
  have ht8 : ‖(6 * a 2 θ * (b 1 θ) ^ 2 + 12 * a 1 θ * b 1 θ * b 2 θ) * Mf 1 2 θ‖ ≤
      (6 * A₂ + 12 * A₁) * M 1 2 := by
    have p1 : ‖6 * a 2 θ * (b 1 θ) ^ 2‖ ≤ 6 * A₂ := by
      simpa using hmul (hmul hc6 ha2) (hpow 2 hb1)
    have p2 : ‖12 * a 1 θ * b 1 θ * b 2 θ‖ ≤ 12 * A₁ := by
      simpa using hmul (hmul (hmul hc12 ha1) hb1) hb2
    exact hmul (hadd p1 p2) (hMf_le 1 2 (by omega) (by omega))
  have ht9 : ‖(6 * (b 1 θ) ^ 2 * b 2 θ) * Mf 0 3 θ‖ ≤ 6 * M 0 3 := by
    have p1 : ‖6 * (b 1 θ) ^ 2 * b 2 θ‖ ≤ 6 := by
      simpa using hmul (hmul hc6 (hpow 2 hb1)) hb2
    exact hmul p1 (hMf_le 0 3 (by omega) (by omega))
  have ht10 : ‖(a 1 θ) ^ 4 * Mf 4 0 θ‖ ≤ (A₁ ^ 4) * M 4 0 :=
    hmul (hpow 4 ha1) (hMf_le 4 0 (by omega) (by omega))
  have ht11 : ‖(4 * (a 1 θ) ^ 3 * b 1 θ) * Mf 3 1 θ‖ ≤ (4 * A₁ ^ 3) * M 3 1 := by
    have p1 : ‖4 * (a 1 θ) ^ 3 * b 1 θ‖ ≤ 4 * A₁ ^ 3 := by
      simpa using hmul (hmul hc4 (hpow 3 ha1)) hb1
    exact hmul p1 (hMf_le 3 1 (by omega) (by omega))
  have ht12 : ‖(6 * (a 1 θ) ^ 2 * (b 1 θ) ^ 2) * Mf 2 2 θ‖ ≤ (6 * A₁ ^ 2) * M 2 2 := by
    have p1 : ‖6 * (a 1 θ) ^ 2 * (b 1 θ) ^ 2‖ ≤ 6 * A₁ ^ 2 := by
      simpa using hmul (hmul hc6 (hpow 2 ha1)) (hpow 2 hb1)
    exact hmul p1 (hMf_le 2 2 (by omega) (by omega))
  have ht13 : ‖(4 * a 1 θ * (b 1 θ) ^ 3) * Mf 1 3 θ‖ ≤ (4 * A₁) * M 1 3 := by
    have p1 : ‖4 * a 1 θ * (b 1 θ) ^ 3‖ ≤ 4 * A₁ := by
      simpa using hmul (hmul hc4 ha1) (hpow 3 hb1)
    exact hmul p1 (hMf_le 1 3 (by omega) (by omega))
  have ht14 : ‖(b 1 θ) ^ 4 * Mf 0 4 θ‖ ≤ M 0 4 := by
    have p1 : ‖(b 1 θ) ^ 4‖ ≤ 1 := by simpa using hpow 4 hb1
    simpa using hmul p1 (hMf_le 0 4 (by omega) (by omega))
  dsimp [F₄, mehlerFourthDerivMajorant]
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
    (hadd ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9) ht10) ht11) ht12) ht13) ht14

end

end TruthMines.RealGrothendieckConstant
