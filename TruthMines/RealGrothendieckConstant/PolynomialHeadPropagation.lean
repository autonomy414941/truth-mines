import TruthMines.RealGrothendieckConstant.ConditionalHermiteTransforms
import TruthMines.RealGrothendieckConstant.PeriodicWaveSobolevBounds
import TruthMines.RealGrothendieckConstant.MehlerKernelSeries

/-!
# Polynomial Head Propagation and Kronecker Contraction Soundness

This module establishes the unconditional analytical bridge from the exact Taylor
coefficients `multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly m`
(`1 ≤ m ≤ N + 1`) to finite-degree, finite-mode Hermite-Fourier contractions:

1. **1D Core+Tail Gaussian-Weighted Hermite Bessel Bound**
   (`sum_sq_hermiteComplexCoeff_sub_le_of_window`): Using a `20`-periodic `C⁵`-windowed inner
   wave `innerPeriodicWaveWin` matching `innerPeriodicWave` on `[-9, 9]`, the Gaussian tail
   `|y| > 9` contributes `< 10⁻¹⁷` to the `L²(γ₁)` squared error, reducing 1D Hermite
   approximation to uniform periodic approximation on `[-10, 10]`.
2. **Exact 1D Hermite Mode Formula & 4D Tensor Product Perturbation**
   (`hermiteComplexCoeff_cexp`, `sum_sq_prod_four_complex_sub_le`): Expresses 1D Gaussian-Hermite
   integrals of `exp(i α y)` in closed form and propagates 1D `ℓ²` error `η` to 4D tensor products
   with factor `4 η`.
3. **`ℓ²`-to-`ℓ¹` Head Perturbation Transfer Without `√N` Loss**
   (`sum_abs_multiGaussianPolyCoeff_sub_le`, `sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd`):
   Bounds `∑_{k=0}^N |multiGaussianPolyCoeff Φ P (k + 1) - cApprox (k + 1)|` — matching the exact
   head-error norm in `realGrothendieckConstant_lt_of_mixtureBudgets` — by `π · ‖A - Aapprox‖_{ℓ²}`
   via Fubini and `polyL1Norm (P^j (-X)^s) ≤ 1`.
4. **Kronecker-Packed `Nat` Polynomial Soundness** (`polyOfNat`, `polyOfNat_eq_of_lt`):
   Certifies extraction of polynomial coefficients from `W`-bit Kronecker-packed `Nat` integers.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

noncomputable section

open scoped Real BigOperators
open MeasureTheory ProbabilityTheory

/-! ## 1. Smooth Windowing and 1D Core+Tail Gaussian Bessel Bound -/

/-- `C⁵` smooth step function on `[0, 1]`, clamped to `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
def smoothStepC5 (u : ℝ) : ℝ :=
  let t := max 0 (min 1 u)
  t ^ 6 * (462 - 1980 * t + 3465 * t ^ 2 - 3080 * t ^ 3 + 1386 * t ^ 4 - 252 * t ^ 5)

lemma smoothStepC5_nonpos {u : ℝ} (hu : u ≤ 0) : smoothStepC5 u = 0 := by
  unfold smoothStepC5
  have ht : max (0 : ℝ) (min 1 u) = 0 := max_eq_left (le_trans (min_le_right 1 u) hu)
  simp [ht]

lemma smoothStepC5_one_le {u : ℝ} (hu : 1 ≤ u) : smoothStepC5 u = 1 := by
  unfold smoothStepC5
  have ht : max (0 : ℝ) (min 1 u) = 1 := by
    rw [min_eq_left hu]
    exact max_eq_right zero_le_one
  simp [ht]; norm_num

lemma measurable_smoothStepC5 : Measurable smoothStepC5 := by
  unfold smoothStepC5
  have hcl : Measurable (fun u : ℝ => max 0 (min 1 u)) :=
    measurable_const.max (measurable_const.min measurable_id)
  refine (hcl.pow_const 6).mul ?_
  fun_prop

lemma innerPeriodicWave_continuous : Continuous innerPeriodicWave :=
  continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0

/-- `20`-periodic `C⁵`-windowed inner wave matching `innerPeriodicWave` on `[-9, 9]`. -/
def innerPeriodicWaveWin (y : ℝ) : ℝ :=
  let y0 := Int.fract ((y + 10) / 20) * 20 - 10
  innerPeriodicWave y0 * (1 - smoothStepC5 (|y0| - 9))

lemma measurable_innerPeriodicWaveWin : Measurable innerPeriodicWaveWin := by
  unfold innerPeriodicWaveWin
  have hfract : Measurable (Int.fract : ℝ → ℝ) := by
    have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
      Monotone.measurable fun _ _ hab => Int.cast_le.mpr (Int.floor_mono hab)
    have hid : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := by ext x; rfl
    rw [hid]
    exact measurable_id.sub hfl
  have hy0 : Measurable (fun y : ℝ => Int.fract ((y + 10) / 20) * 20 - 10) := by
    have h1 : Measurable (fun y : ℝ => (y + 10) / 20) := (measurable_id.add_const 10).div_const 20
    exact ((hfract.comp h1).mul_const 20).sub_const 10
  have hinner : Measurable (fun y : ℝ => innerPeriodicWave (Int.fract ((y + 10) / 20) * 20 - 10)) :=
    innerPeriodicWave_continuous.measurable.comp hy0
  have habs : Measurable (fun y : ℝ => |Int.fract ((y + 10) / 20) * 20 - 10| - 9) :=
    (continuous_abs.measurable.comp hy0).sub_const 9
  exact hinner.mul (measurable_const.sub (measurable_smoothStepC5.comp habs))

lemma innerPeriodicWaveWin_eq_on_Icc {y : ℝ} (hy : |y| ≤ 9) :
    innerPeriodicWaveWin y = innerPeriodicWave y := by
  unfold innerPeriodicWaveWin
  dsimp only
  have hlo : (0 : ℝ) ≤ (y + 10) / 20 := by linarith [abs_le.mp hy]
  have hhi : (y + 10) / 20 < 1 := by linarith [abs_le.mp hy]
  have hfr : Int.fract ((y + 10) / 20) = (y + 10) / 20 :=
    Int.fract_eq_self.mpr ⟨hlo, hhi⟩
  have hy0 : Int.fract ((y + 10) / 20) * 20 - 10 = y := by rw [hfr]; ring
  have hstep : smoothStepC5 (|y| - 9) = 0 := smoothStepC5_nonpos (by linarith)
  rw [hy0, hstep]
  ring

lemma innerPeriodicWaveWin_periodic (y : ℝ) :
    innerPeriodicWaveWin (y + 20) = innerPeriodicWaveWin y := by
  unfold innerPeriodicWaveWin
  have hadd : (y + 20 + 10) / 20 = (y + 10) / 20 + 1 := by ring
  rw [hadd, Int.fract_add_one]

/-- Gaussian tail probability bound `4 · γ₁({y : |y| > 9}) ≤ 10⁻¹⁷`. -/
lemma gaussianTail_abs_gt_nine :
    (∫ y : ℝ, (if |y| ≤ 9 then (0 : ℝ) else 4) ∂gaussianReal 0 1) ≤ (1 : ℝ) / 10 ^ 17 := by
  have hmeas_ind : Measurable (fun y : ℝ => if |y| ≤ 9 then (0 : ℝ) else (4 : ℝ)) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hsmul : (∫ x : ℝ, gaussianPDFReal 0 1 x • (if |x| ≤ 9 then (0 : ℝ) else 4)) =
      ∫ y : ℝ, (if |y| ≤ 9 then (0 : ℝ) else 4) * gaussianPDFReal 0 1 y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hsmul]
  have hint_const : Integrable (fun y : ℝ => (4 : ℝ) * gaussianPDFReal 0 1 y) := by
    simpa [smul_eq_mul] using (integrable_gaussianPDFReal 0 1).const_mul 4
  have hint_tail : Integrable (fun y : ℝ =>
      (if |y| ≤ 9 then (0 : ℝ) else (4 : ℝ)) * gaussianPDFReal 0 1 y) := by
    refine hint_const.mono' (hmeas_ind.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [zero_mul, abs_zero]
      exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 y)
    · rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (gaussianPDFReal_nonneg 0 1 y)]
  have hdom : ∀ y : ℝ,
      (if |y| ≤ 9 then (0 : ℝ) else (4 : ℝ)) * gaussianPDFReal 0 1 y ≤
        (if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0) +
        (if 9 < -y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * (-y)) else 0) := by
    intro y
    have hpdf_le : ∀ t : ℝ, 9 < t →
        gaussianPDFReal 0 1 t ≤ (2 : ℝ)⁻¹ * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * t) := by
      intro t ht
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, sub_zero, mul_one]
      have hsq : -t ^ 2 / 2 ≤ 81 / 2 + (-9 : ℝ) * t := by nlinarith
      have hexp : Real.exp (-t ^ 2 / 2) ≤ Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hsq
      have hsqrt : (Real.sqrt (2 * π))⁻¹ ≤ (2 : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
        calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      calc (Real.sqrt (2 * π))⁻¹ * Real.exp (-t ^ 2 / 2)
          ≤ (2 : ℝ)⁻¹ * (Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * t)) :=
            mul_le_mul hsqrt hexp (Real.exp_pos _).le (by norm_num)
        _ = (2 : ℝ)⁻¹ * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * t) := by ring
    have hpdf_even : gaussianPDFReal 0 1 (-y) = gaussianPDFReal 0 1 y := by
      simp [gaussianPDFReal_def]
    by_cases hy : |y| ≤ 9
    · simp only [hy, ↓reduceIte, zero_mul]
      have h1 : ¬(9 < y) := by linarith [abs_le.mp hy]
      have h2 : ¬(9 < -y) := by linarith [abs_le.mp hy]
      simp [h1, h2]
    · simp only [hy, ↓reduceIte]
      rcases lt_or_ge 9 y with hy_pos | hy_le
      · have h2 : ¬(9 < -y) := by linarith
        simp only [hy_pos, ↓reduceIte, h2, add_zero]
        linarith [hpdf_le y hy_pos]
      · have hy_neg : 9 < -y := by
          rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have h1 : ¬(9 < y) := by linarith
        simp only [h1, ↓reduceIte, hy_neg, zero_add]
        rw [← hpdf_even]
        linarith [hpdf_le (-y) hy_neg]
  have hint_pos_tail : Integrable (fun y : ℝ =>
      if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0) := by
    have h_eq : (fun y : ℝ =>
        if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0) =
        Set.indicator (Set.Ioi 9)
          (fun y => ((2 : ℝ) * Real.exp (81 / 2)) * Real.exp ((-9 : ℝ) * y)) := by
      ext y; simp [Set.indicator_apply, Set.mem_Ioi, mul_assoc]
    rw [h_eq, integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-9 : ℝ) < 0) 9).const_mul _
  have hint_neg_tail : Integrable (fun y : ℝ =>
      if 9 < -y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * (-y)) else 0) := by
    simpa using hint_pos_tail.comp_neg
  have hle_int : (∫ y : ℝ, (if |y| ≤ 9 then (0 : ℝ) else 4) * gaussianPDFReal 0 1 y) ≤
      (∫ y : ℝ, if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0) +
      (∫ y : ℝ, if 9 < -y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * (-y)) else 0) := by
    rw [← integral_add hint_pos_tail hint_neg_tail]
    exact integral_mono hint_tail (hint_pos_tail.add hint_neg_tail) hdom
  have hval_pos : (∫ y : ℝ,
      if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0) =
      (2 / 9 : ℝ) * Real.exp (-81 / 2) := by
    have h_eq : (fun y : ℝ =>
        if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0) =
        Set.indicator (Set.Ioi 9)
          (fun y => ((2 : ℝ) * Real.exp (81 / 2)) * Real.exp ((-9 : ℝ) * y)) := by
      ext y; simp [Set.indicator_apply, Set.mem_Ioi, mul_assoc]
    rw [h_eq, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-9 : ℝ) < 0) 9]
    have hexp_combine : Real.exp (81 / 2 : ℝ) * (-Real.exp ((-9 : ℝ) * 9) / (-9 : ℝ)) =
        (1 / 9 : ℝ) * (Real.exp (81 / 2 : ℝ) * Real.exp (-81 : ℝ)) := by
      norm_num; ring
    rw [mul_assoc, hexp_combine, ← Real.exp_add]
    norm_num
    ring
  have hval_neg : (∫ y : ℝ,
      if 9 < -y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * (-y)) else 0) =
      (2 / 9 : ℝ) * Real.exp (-81 / 2) := by
    rw [integral_neg_eq_self (f := fun y =>
      if 9 < y then (2 : ℝ) * Real.exp (81 / 2) * Real.exp ((-9 : ℝ) * y) else 0)]
    exact hval_pos
  have hexp_bound : Real.exp (-81 / 2 : ℝ) ≤ (1 : ℝ) / 10 ^ 17 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h40 : (10 : ℝ) ^ 17 ≤ (2.7 : ℝ) ^ 40 := by norm_num
    have he40 : (10 : ℝ) ^ 17 ≤ Real.exp 40 := by
      calc (10 : ℝ) ^ 17 ≤ (2.7 : ℝ) ^ 40 := h40
        _ ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) h1.le 40
        _ = Real.exp ((40 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul (1 : ℝ) 40).symm
        _ = Real.exp 40 := by norm_num
    have he405 : (10 : ℝ) ^ 17 ≤ Real.exp (81 / 2 : ℝ) :=
      he40.trans (Real.exp_le_exp.mpr (by norm_num))
    have hneg : (-81 / 2 : ℝ) = -(81 / 2 : ℝ) := by ring
    rw [hneg, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr he405
  calc (∫ y : ℝ, (if |y| ≤ 9 then (0 : ℝ) else 4) * gaussianPDFReal 0 1 y)
      ≤ (2 / 9 : ℝ) * Real.exp (-81 / 2) + (2 / 9 : ℝ) * Real.exp (-81 / 2) := by
          linarith [hle_int, hval_pos, hval_neg]
    _ = (4 / 9 : ℝ) * Real.exp (-81 / 2) := by ring
    _ ≤ (4 / 9 : ℝ) * ((1 : ℝ) / 10 ^ 17) := by
          exact mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
    _ ≤ (1 : ℝ) / 10 ^ 17 := by linarith

/-- 1D complex Hermite coefficient `∫ (normHermite k y : ℂ) * F y ∂γ₁`. -/
def hermiteComplexCoeff (F : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ y : ℝ, (normHermite k y : ℂ) * F y ∂(gaussianReal 0 1)

/-- **1D Core+Tail Complex Hermite Bessel Bound**:
If `E : ℝ → ℂ` is `20`-periodic and approximates `cexp (I * (n / 4) * innerPeriodicWaveWin y)`
within `δ` on `[-10, 10]`, then `E` approximates the unwindowed wave
`cexp (I * (n / 4) * innerPeriodicWave y)` in `ℓ²` Hermite coefficients within `δ + 10⁻⁸`. -/
theorem sum_sq_hermiteComplexCoeff_sub_le_of_window (n : ℕ) {E : ℝ → ℂ}
    (hE_meas : Measurable E) (hE_per : ∀ y : ℝ, E (y + 20) = E y)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hE_bd : ∀ y ∈ Set.Icc (-10 : ℝ) 10,
      ‖Complex.exp (Complex.I * (((n : ℝ) / 4 : ℝ) * innerPeriodicWaveWin y : ℝ)) - E y‖ ≤ δ)
    (S : Finset ℕ) :
    (∑ k ∈ S,
      ‖hermiteComplexCoeff (fun y => Complex.exp (Complex.I * (((n : ℝ) / 4 : ℝ) * innerPeriodicWave y : ℝ))) k -
        hermiteComplexCoeff E k‖ ^ 2) ≤ (δ + 1 / 10 ^ 8) ^ 2 := by
  let F : ℝ → ℂ := fun y => Complex.exp (Complex.I * (((n : ℝ) / 4 : ℝ) * innerPeriodicWave y : ℝ))
  let Fw : ℝ → ℂ := fun y => Complex.exp (Complex.I * (((n : ℝ) / 4 : ℝ) * innerPeriodicWaveWin y : ℝ))
  have hF_meas : Measurable F :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul innerPeriodicWave_continuous)))).measurable
  have hFw_meas : Measurable Fw :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_innerPeriodicWaveWin)))
  have hnorm_unit : ∀ (g : ℝ → ℝ) (y : ℝ),
      ‖Complex.exp (Complex.I * (((n : ℝ) / 4 : ℝ) * g y : ℝ))‖ = 1 := fun g y => by
    have heq : Complex.I * (((n : ℝ) / 4 : ℝ) * g y : ℝ) = (((n : ℝ) / 4 * g y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hFw_unif : ∀ y : ℝ, ‖Fw y - E y‖ ≤ δ := by
    intro y
    let k : ℤ := ⌊(y + 10) / 20⌋
    let y0 : ℝ := y - (k : ℝ) * 20
    have hy0_mem : y0 ∈ Set.Icc (-10 : ℝ) 10 := by
      have hfl := Int.floor_le ((y + 10) / 20)
      have hlt := Int.lt_floor_add_one ((y + 10) / 20)
      constructor <;> dsimp [y0, k] <;> linarith
    have hshift_per : ∀ (g : ℝ → ℂ), (∀ t, g (t + 20) = g t) →
        ∀ (m : ℤ) (t : ℝ), g (t + (m : ℝ) * 20) = g t := by
      intro g hg m t
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
          have ih' : g (t + (m : ℝ) * 20) = g t := by simpa using ih
          push_cast
          have heq : t + ((m : ℝ) + 1) * 20 = (t + (m : ℝ) * 20) + 20 := by ring
          rw [heq, hg, ih']
      | pred m ih =>
          have ih' : g (t + (-(m : ℝ)) * 20) = g t := by simpa using ih
          push_cast
          have heq : (t + (-(m : ℝ) - 1) * 20) + 20 = t + (-(m : ℝ)) * 20 := by ring
          rw [← ih', ← heq, hg]
    have hFw_per : ∀ t, Fw (t + 20) = Fw t := fun t => by
      dsimp [Fw]; rw [innerPeriodicWaveWin_periodic]
    have hy_eq : y0 + (k : ℝ) * 20 = y := sub_add_cancel y ((k : ℝ) * 20)
    have h1 : Fw y = Fw y0 := by
      have h := hshift_per Fw hFw_per k y0
      rwa [hy_eq] at h
    have h2 : E y = E y0 := by
      have h := hshift_per E hE_per k y0
      rwa [hy_eq] at h
    rw [h1, h2]
    exact hE_bd y0 hy0_mem
  have h_win_E : (∑ k ∈ S, ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖ ^ 2) ≤ δ ^ 2 :=
    sum_sq_normHermite_complex_sub_le hFw_meas hE_meas
      (fun y => (hnorm_unit innerPeriodicWaveWin y).le) hFw_unif S
  have h_F_win : (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ ^ 2) ≤
      (1 / 10 ^ 8 : ℝ) ^ 2 := by
    let Δ : ℝ → ℂ := fun y => F y - Fw y
    let Δre : ℝ → ℝ := fun y => (Δ y).re
    let Δim : ℝ → ℝ := fun y => (Δ y).im
    have hΔ_meas : Measurable Δ := hF_meas.sub hFw_meas
    have hΔ_bd : ∀ y, ‖Δ y‖ ≤ 2 := fun y =>
      (norm_sub_le _ _).trans
        (by linarith [hnorm_unit innerPeriodicWave y, hnorm_unit innerPeriodicWaveWin y])
    have hΔre_mem : MemLp Δre 2 (gaussianReal 0 1) :=
      MemLp.of_bound (Complex.continuous_re.measurable.comp hΔ_meas).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm (Δ y)).trans (hΔ_bd y))
    have hΔim_mem : MemLp Δim 2 (gaussianReal 0 1) :=
      MemLp.of_bound (Complex.continuous_im.measurable.comp hΔ_meas).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm (Δ y)).trans (hΔ_bd y))
    have hF_mem : MemLp F 2 (gaussianReal 0 1) :=
      MemLp.of_bound hF_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => (hnorm_unit _ y).le)
    have hFw_mem : MemLp Fw 2 (gaussianReal 0 1) :=
      MemLp.of_bound hFw_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => (hnorm_unit _ y).le)
    have hpsi_c : ∀ k : ℕ, MemLp (fun y : ℝ => (normHermite k y : ℂ)) 2 (gaussianReal 0 1) := by
      intro k
      refine (memLp_two_iff_integrable_sq_norm
        (Complex.continuous_ofReal.measurable.comp (measurable_normHermite k)).aestronglyMeasurable).mpr ?_
      simpa [Complex.norm_real, sq_abs] using (memLp_normHermite k).integrable_sq
    have hterm : ∀ k : ℕ,
        ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ ^ 2 =
          (∫ y, Δre y * normHermite k y ∂(gaussianReal 0 1)) ^ 2 +
          (∫ y, Δim y * normHermite k y ∂(gaussianReal 0 1)) ^ 2 := by
      intro k
      have hsub : hermiteComplexCoeff F k - hermiteComplexCoeff Fw k =
          ∫ y, (normHermite k y : ℂ) * Δ y ∂(gaussianReal 0 1) := by
        unfold hermiteComplexCoeff
        have hi1 : Integrable (fun y : ℝ => (normHermite k y : ℂ) * F y) (gaussianReal 0 1) :=
          (hpsi_c k).integrable_mul hF_mem
        have hi2 : Integrable (fun y : ℝ => (normHermite k y : ℂ) * Fw y) (gaussianReal 0 1) :=
          (hpsi_c k).integrable_mul hFw_mem
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp [Δ]; ring)
      rw [hsub]
      let z : ℂ := ∫ y, (normHermite k y : ℂ) * Δ y ∂(gaussianReal 0 1)
      have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hΔ_mem_c : MemLp Δ 2 (gaussianReal 0 1) :=
        MemLp.of_bound hΔ_meas.aestronglyMeasurable 2 (Filter.Eventually.of_forall hΔ_bd)
      have hint_c : Integrable (fun y : ℝ => (normHermite k y : ℂ) * Δ y) (gaussianReal 0 1) :=
        (hpsi_c k).integrable_mul hΔ_mem_c
      have hz_re : z.re = ∫ y, Δre y * normHermite k y ∂(gaussianReal 0 1) := by
        dsimp [z, Δre]
        have hcomm := Complex.reCLM.integral_comp_comm hint_c
        dsimp at hcomm
        rw [← hcomm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [mul_comm])
      have hz_im : z.im = ∫ y, Δim y * normHermite k y ∂(gaussianReal 0 1) := by
        dsimp [z, Δim]
        have hcomm := Complex.imCLM.integral_comp_comm hint_c
        dsimp at hcomm
        rw [← hcomm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [mul_comm])
      rw [hz_sq, hz_re, hz_im]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hre_le := bessel_sum_sq_le_integral_sq memLp_normHermite
      integral_normHermite_mul_normHermite hΔre_mem S
    have him_le := bessel_sum_sq_le_integral_sq memLp_normHermite
      integral_normHermite_mul_normHermite hΔim_mem S
    have hadd : (∫ y, (Δre y) ^ 2 ∂(gaussianReal 0 1)) + (∫ y, (Δim y) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ y, ‖Δ y‖ ^ 2 ∂(gaussianReal 0 1) := by
      have hi1 : Integrable (fun y => (Δre y) ^ 2) (gaussianReal 0 1) := hΔre_mem.integrable_sq
      have hi2 : Integrable (fun y => (Δim y) ^ 2) (gaussianReal 0 1) := hΔim_mem.integrable_sq
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change (Δre y) ^ 2 + (Δim y) ^ 2 = ‖Δ y‖ ^ 2
      dsimp [Δre, Δim]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm_le : (∫ y, ‖Δ y‖ ^ 2 ∂(gaussianReal 0 1)) ≤
        ∫ y : ℝ, (if |y| ≤ 9 then (0 : ℝ) else 4) ∂(gaussianReal 0 1) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_ ?_
      · refine Integrable.of_bound
          (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
            measurable_const measurable_const).aestronglyMeasurable
          4 (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num
      · filter_upwards with y
        by_cases hy : |y| ≤ 9
        · simp only [hy, ↓reduceIte]
          have heq : Δ y = 0 := by
            dsimp [Δ, F, Fw]
            rw [innerPeriodicWaveWin_eq_on_Icc hy, sub_self]
          simp [heq]
        · simp only [hy, ↓reduceIte]
          have h2 : ‖Δ y‖ ≤ 2 := hΔ_bd y
          nlinarith [norm_nonneg (Δ y)]
    have h17 : (1 : ℝ) / 10 ^ 17 ≤ (1 / 10 ^ 8 : ℝ) ^ 2 := by norm_num
    linarith [hre_le, him_le, hadd, hnorm_le, gaussianTail_abs_gt_nine, h17]
  have htri : (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff E k‖ ^ 2) ≤
      (Real.sqrt (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ ^ 2) +
       Real.sqrt (∑ k ∈ S, ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖ ^ 2)) ^ 2 := by
    have hsq_sum : (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff E k‖ ^ 2) ≤
        ∑ k ∈ S, (‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ +
          ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hle : ‖hermiteComplexCoeff F k - hermiteComplexCoeff E k‖ ≤
          ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ +
            ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (hermiteComplexCoeff F k - hermiteComplexCoeff Fw k)
            (hermiteComplexCoeff Fw k - hermiteComplexCoeff E k)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    let A := ∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ ^ 2
    let B := ∑ k ∈ S, ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖ ^ 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun k => ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖)
      (fun k => ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖)
    have hcross : (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ *
        ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖) ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    calc (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff E k‖ ^ 2)
        ≤ ∑ k ∈ S, (‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ ^ 2 +
            2 * (‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ *
              ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖) +
            ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖ ^ 2) := by
          refine hsq_sum.trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring))
      _ = A + 2 * (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ *
            ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖) + B := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, A, B]
      _ ≤ A + 2 * (Real.sqrt A * Real.sqrt B) + B := by linarith
      _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          ring
  have hs1 : Real.sqrt (∑ k ∈ S, ‖hermiteComplexCoeff F k - hermiteComplexCoeff Fw k‖ ^ 2) ≤ 1 / 10 ^ 8 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h_F_win⟩
  have hs2 : Real.sqrt (∑ k ∈ S, ‖hermiteComplexCoeff Fw k - hermiteComplexCoeff E k‖ ^ 2) ≤ δ :=
    Real.sqrt_le_iff.mpr ⟨hδ, h_win_E⟩
  exact htri.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-! ## 2. Exact 1D Hermite Mode Formula & 4D Tensor Product Perturbation -/

/-- Exact 1D Gaussian-Hermite mode `α^k / √(k!) · exp(-α² / 2)`. -/
def hermiteGaussMode (α : ℝ) (k : ℕ) : ℝ :=
  α ^ k / Real.sqrt (Nat.factorial k) * Real.exp (-α ^ 2 / 2)

lemma hermiteComplexCoeff_cexp (α : ℝ) (k : ℕ) :
    hermiteComplexCoeff (fun y => Complex.exp ((α * y : ℝ) * Complex.I)) k =
      (Complex.I ^ k) * (hermiteGaussMode α k : ℂ) := by
  unfold hermiteComplexCoeff hermiteGaussMode
  have h := integral_normHermite_mul_cexp α k
  have heq : (fun y : ℝ => (normHermite k y : ℂ) * Complex.exp ((α * y : ℝ) * Complex.I)) =
      (fun x : ℝ => (normHermite k x : ℂ) * Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)) := by
    ext y; push_cast; rfl
  have hexp : Complex.exp (-(α : ℂ) ^ 2 / 2) = (Real.exp (-α ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [heq, h, mul_pow, hexp]
  push_cast
  ring

/-- **4D Tensor-Product `ℓ²` Perturbation Bound**:
If 1D complex sequences `u, v : ℕ → ℂ` satisfy `∑_{k ∈ S₁} ‖u k‖² ≤ 1`,
`∑_{k ∈ S₁} ‖v k‖² ≤ 1`, and `∑_{k ∈ S₁} ‖u k - v k‖² ≤ η²`, then over any 4D multi-index
set `T ⊆ S₁⁴`, `∑_{β ∈ T} ‖∏_{r < 4} u(β r) - ∏_{r < 4} v(β r)‖² ≤ (4 η)²`. -/
theorem sum_sq_prod_four_complex_sub_le {u v : ℕ → ℂ} (S₁ : Finset ℕ)
    (hu : (∑ k ∈ S₁, ‖u k‖ ^ 2) ≤ 1)
    (hv : (∑ k ∈ S₁, ‖v k‖ ^ 2) ≤ 1)
    {η : ℝ}
    (huv : (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) ≤ η ^ 2)
    (T : Finset (Fin 4 → ℕ)) (hT : ∀ β ∈ T, ∀ r : Fin 4, β r ∈ S₁) :
    (∑ β ∈ T, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2) ≤ (4 * η) ^ 2 := by
  let Box : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => S₁
  have hsub : T ⊆ Box := fun β hβ => Fintype.mem_piFinset.mpr (hT β hβ)
  have hpt : ∀ β : Fin 4 → ℕ,
      ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2 ≤
        4 * (‖u (β 0) - v (β 0)‖ ^ 2 * ‖u (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 +
             ‖v (β 0)‖ ^ 2 * ‖u (β 1) - v (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 +
             ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖u (β 2) - v (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 +
             ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖v (β 2)‖ ^ 2 * ‖u (β 3) - v (β 3)‖ ^ 2) := by
    intro β
    have hprod_eq : ∀ f : Fin 4 → ℂ, (∏ r : Fin 4, f r) = f 0 * f 1 * f 2 * f 3 := by
      intro f
      rw [Fin.prod_univ_four]
    rw [hprod_eq (fun r => u (β r)), hprod_eq (fun r => v (β r))]
    have htel : u (β 0) * u (β 1) * u (β 2) * u (β 3) - v (β 0) * v (β 1) * v (β 2) * v (β 3) =
        ((u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3) +
         v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3)) +
        (v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3) +
         v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3))) := by ring
    rw [htel]
    have htri : ‖((u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3) +
         v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3)) +
        (v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3) +
         v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3)))‖ ≤
        ‖(u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3)‖ +
        ‖v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3)‖ +
        ‖v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3)‖ +
        ‖v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3))‖ := by
      have h12 := norm_add_le
        ((u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3) +
          v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3))
        (v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3) +
          v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3)))
      have h1 := norm_add_le
        ((u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3))
        (v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3))
      have h2 := norm_add_le
        (v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3))
        (v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3)))
      linarith
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp only [norm_mul] at hsq_le
    let x1 := ‖u (β 0) - v (β 0)‖ * ‖u (β 1)‖ * ‖u (β 2)‖ * ‖u (β 3)‖
    let x2 := ‖v (β 0)‖ * ‖u (β 1) - v (β 1)‖ * ‖u (β 2)‖ * ‖u (β 3)‖
    let x3 := ‖v (β 0)‖ * ‖v (β 1)‖ * ‖u (β 2) - v (β 2)‖ * ‖u (β 3)‖
    let x4 := ‖v (β 0)‖ * ‖v (β 1)‖ * ‖v (β 2)‖ * ‖u (β 3) - v (β 3)‖
    have h4sq : (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
      nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4),
        sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
    refine hsq_le.trans (h4sq.trans (le_of_eq ?_))
    dsimp [x1, x2, x3, x4]; ring
  have hbox_fac : ∀ f0 f1 f2 f3 : ℕ → ℝ,
      (∑ β ∈ Box, f0 (β 0) * f1 (β 1) * f2 (β 2) * f3 (β 3)) =
        (∑ k ∈ S₁, f0 k) * (∑ k ∈ S₁, f1 k) * (∑ k ∈ S₁, f2 k) * (∑ k ∈ S₁, f3 k) := by
    intro f0 f1 f2 f3
    let F4 : Fin 4 → ℕ → ℝ := ![f0, f1, f2, f3]
    have h1 := (Finset.prod_univ_sum (fun _ : Fin 4 => S₁) F4).symm
    rw [Fin.prod_univ_four] at h1
    have h2 : (∑ β ∈ Box, ∏ i : Fin 4, F4 i (β i)) =
        ∑ β ∈ Box, f0 (β 0) * f1 (β 1) * f2 (β 2) * f3 (β 3) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Fin.prod_univ_four]; rfl
    rw [← h2, h1]; rfl
  have hle_one_mul : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      a ≤ η ^ 2 → b ≤ 1 → c ≤ 1 → d ≤ 1 → a * b * c * d ≤ η ^ 2 := by
    intro a b c d ha hb hc hd ha' hb' hc' hd'
    calc a * b * c * d ≤ η ^ 2 * 1 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul ha' hb' hb (sq_nonneg η)) hc' hc (by positivity))
            hd' hd (by positivity)
      _ = η ^ 2 := by ring
  have hnn_u : 0 ≤ ∑ k ∈ S₁, ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_v : 0 ≤ ∑ k ∈ S₁, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_d : 0 ≤ ∑ k ∈ S₁, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ β ∈ T, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2)
      ≤ ∑ β ∈ Box, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ β ∈ Box,
          4 * (‖u (β 0) - v (β 0)‖ ^ 2 * ‖u (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 +
               ‖v (β 0)‖ ^ 2 * ‖u (β 1) - v (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 +
               ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖u (β 2) - v (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 +
               ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖v (β 2)‖ ^ 2 * ‖u (β 3) - v (β 3)‖ ^ 2) :=
        Finset.sum_le_sum fun β _ => hpt β
    _ = 4 * ((∑ β ∈ Box, ‖u (β 0) - v (β 0)‖ ^ 2 * ‖u (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2) +
             (∑ β ∈ Box, ‖v (β 0)‖ ^ 2 * ‖u (β 1) - v (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2) +
             (∑ β ∈ Box, ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖u (β 2) - v (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2) +
             (∑ β ∈ Box, ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖v (β 2)‖ ^ 2 * ‖u (β 3) - v (β 3)‖ ^ 2)) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
    _ ≤ 4 * (η ^ 2 + η ^ 2 + η ^ 2 + η ^ 2) := by
        rw [hbox_fac (fun k => ‖u k - v k‖ ^ 2) (fun k => ‖u k‖ ^ 2) (fun k => ‖u k‖ ^ 2) (fun k => ‖u k‖ ^ 2),
          hbox_fac (fun k => ‖v k‖ ^ 2) (fun k => ‖u k - v k‖ ^ 2) (fun k => ‖u k‖ ^ 2) (fun k => ‖u k‖ ^ 2),
          hbox_fac (fun k => ‖v k‖ ^ 2) (fun k => ‖v k‖ ^ 2) (fun k => ‖u k - v k‖ ^ 2) (fun k => ‖u k‖ ^ 2),
          hbox_fac (fun k => ‖v k‖ ^ 2) (fun k => ‖v k‖ ^ 2) (fun k => ‖v k‖ ^ 2) (fun k => ‖u k - v k‖ ^ 2)]
        have t1 : (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) *
            (∑ k ∈ S₁, ‖u k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) ≤ η ^ 2 :=
          hle_one_mul hnn_d hnn_u hnn_u hnn_u huv hu hu hu
        have t2 : (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) *
            (∑ k ∈ S₁, ‖u k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) ≤ η ^ 2 := by
          have hc : (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) *
              (∑ k ∈ S₁, ‖u k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) =
              (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
              (∑ k ∈ S₁, ‖u k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) := by ring
          rw [hc]
          exact hle_one_mul hnn_d hnn_v hnn_u hnn_u huv hv hu hu
        have t3 : (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
            (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) ≤ η ^ 2 := by
          have hc : (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
              (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) =
              (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
              (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k‖ ^ 2) := by ring
          rw [hc]
          exact hle_one_mul hnn_d hnn_v hnn_v hnn_u huv hv hv hu
        have t4 : (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
            (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) ≤ η ^ 2 := by
          have hc : (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
              (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) =
              (∑ k ∈ S₁, ‖u k - v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) *
              (∑ k ∈ S₁, ‖v k‖ ^ 2) * (∑ k ∈ S₁, ‖v k‖ ^ 2) := by ring
          rw [hc]
          exact hle_one_mul hnn_d hnn_v hnn_v hnn_v huv hv hv hv
        linarith
    _ = (4 * η) ^ 2 := by ring

/-! ## 3. `ℓ²`-to-`ℓ¹` Head Perturbation Transfer (`π · ‖A - Aapprox‖_{ℓ²}`) -/

private lemma poly_pow_coeff_eq_zero_of_lt {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0) :
    ∀ (j m : ℕ), m < j → (P ^ j).coeff m = 0 := by
  intro j
  induction j with
  | zero => intro m hm; omega
  | succ j ih =>
      intro m hm
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rcases Nat.eq_zero_or_pos ab.2 with hb0 | hbpos
      · rw [hb0, hP0, mul_zero]
      · have ha : ab.1 < j := by omega
        rw [ih ab.1 ha, zero_mul]

private lemma mehlerTerm_coeff_eq_zero_of_lt {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0)
    (j s m : ℕ) (hm : m < j + s) :
    (P ^ j * (-Polynomial.X) ^ s).coeff m = 0 := by
  have hnegX : (-Polynomial.X : Polynomial ℝ) ^ s = Polynomial.C ((-1 : ℝ) ^ s) * Polynomial.X ^ s := by
    have h1 : (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    rw [h1, mul_pow, ← Polynomial.C_pow]
  rw [hnegX, mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  split_ifs with hsm
  · have hlt : m - s < j := by omega
    rw [poly_pow_coeff_eq_zero_of_lt hP0 j (m - s) hlt, mul_zero]
  · rw [mul_zero]

private lemma sum_range_abs_mehlerTerm_coeff_le {P : Polynomial ℝ} (hP : polyL1Norm P ≤ 1)
    (M j s : ℕ) :
    (∑ m ∈ Finset.range M, |(P ^ j * (-Polynomial.X) ^ s).coeff m|) ≤ 1 := by
  let Q := P ^ j * (-Polynomial.X) ^ s
  have hQ_l1 : polyL1Norm Q ≤ 1 := by
    have hnegX : polyL1Norm (-Polynomial.X : Polynomial ℝ) ≤ 1 := by
      have h : (-Polynomial.X : Polynomial ℝ) = Polynomial.monomial 1 (-1 : ℝ) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
      rw [h]; simpa using polyL1Norm_monomial 1 (-1 : ℝ)
    calc polyL1Norm (P ^ j * (-Polynomial.X) ^ s)
        ≤ polyL1Norm (P ^ j) * polyL1Norm ((-Polynomial.X : Polynomial ℝ) ^ s) := polyL1Norm_mul_le _ _
      _ ≤ (polyL1Norm P) ^ j * (polyL1Norm (-Polynomial.X : Polynomial ℝ)) ^ s :=
          mul_le_mul (polyL1Norm_pow_le P j) (polyL1Norm_pow_le _ s)
            (polyL1Norm_nonneg _) (pow_nonneg (polyL1Norm_nonneg P) j)
      _ ≤ 1 ^ j * 1 ^ s :=
          mul_le_mul (pow_le_pow_left₀ (polyL1Norm_nonneg P) hP j)
            (pow_le_pow_left₀ (polyL1Norm_nonneg _) hnegX s)
            (pow_nonneg (polyL1Norm_nonneg _) s) (by positivity)
      _ = 1 := by simp
  calc (∑ m ∈ Finset.range M, |Q.coeff m|)
      ≤ ∑' m : ℕ, |Q.coeff m| :=
        (summable_abs_poly_coeff Q).sum_le_tsum (Finset.range M) (fun _ _ => abs_nonneg _)
    _ = polyL1Norm Q := tsum_abs_poly_coeff_eq_polyL1Norm Q
    _ ≤ 1 := hQ_l1

private lemma sum_range_succ_abs_mehlerTerm_coeff_le {P : Polynomial ℝ} (hP : polyL1Norm P ≤ 1)
    (N j s : ℕ) :
    (∑ k ∈ Finset.range (N + 1), |(P ^ j * (-Polynomial.X) ^ s).coeff (k + 1)|) ≤ 1 := by
  have hle : (∑ k ∈ Finset.range (N + 1), |(P ^ j * (-Polynomial.X) ^ s).coeff (k + 1)|) ≤
      ∑ m ∈ Finset.range (N + 1 + 1), |(P ^ j * (-Polynomial.X) ^ s).coeff m| := by
    have hsucc : (∑ m ∈ Finset.range (N + 1 + 1), |(P ^ j * (-Polynomial.X) ^ s).coeff m|) =
        (∑ k ∈ Finset.range (N + 1), |(P ^ j * (-Polynomial.X) ^ s).coeff (k + 1)|) +
          |(P ^ j * (-Polynomial.X) ^ s).coeff 0| :=
      Finset.sum_range_succ' (fun m => |(P ^ j * (-Polynomial.X) ^ s).coeff m|) (N + 1)
    rw [hsucc]
    exact le_add_of_nonneg_right (abs_nonneg ((P ^ j * (-Polynomial.X) ^ s).coeff 0))
  exact hle.trans (sum_range_abs_mehlerTerm_coeff_le hP (N + 1 + 1) j s)

private lemma add_sq_le_two_mul_add_sq (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma finset_weighted_sq_sub_le {ι : Type*} (S : Finset ι)
    (A Aapprox W : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : (∑ i ∈ S, (A i) ^ 2) ≤ 1)
    (hA_ap : (∑ i ∈ S, (Aapprox i) ^ 2) ≤ 1)
    (hdiff : (∑ i ∈ S, (A i - Aapprox i) ^ 2) ≤ ε ^ 2)
    (hW_le : ∀ i ∈ S, W i ≤ 1) :
    (π / 2) * (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * W i) ≤ π * ε := by
  have hpi2_nn : (0 : ℝ) ≤ π / 2 := div_nonneg Real.pi_pos.le (by norm_num)
  have hstep1 : (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * W i) ≤
      ∑ i ∈ S, |A i - Aapprox i| * |A i + Aapprox i| := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : |(A i) ^ 2 - (Aapprox i) ^ 2| * W i ≤ |(A i) ^ 2 - (Aapprox i) ^ 2| * 1 :=
      mul_le_mul_of_nonneg_left (hW_le i hi) (abs_nonneg _)
    have h2 : |(A i) ^ 2 - (Aapprox i) ^ 2| * 1 = |A i - Aapprox i| * |A i + Aapprox i| := by
      rw [mul_one, sq_sub_sq, abs_mul, mul_comm]
    exact h2 ▸ h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => |A i - Aapprox i|) (fun i => |A i + Aapprox i|)
  have hcs' : (∑ i ∈ S, |A i - Aapprox i| * |A i + Aapprox i|) ^ 2 ≤
      (∑ i ∈ S, (A i - Aapprox i) ^ 2) * (∑ i ∈ S, (A i + Aapprox i) ^ 2) := by
    refine hcs.trans_eq ?_
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => sq_abs _
  have hstep2 : (∑ i ∈ S, |A i - Aapprox i| * |A i + Aapprox i|) ≤
      Real.sqrt (∑ i ∈ S, (A i - Aapprox i) ^ 2) *
        Real.sqrt (∑ i ∈ S, (A i + Aapprox i) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs'
  have hadd_bd : (∑ i ∈ S, (A i + Aapprox i) ^ 2) ≤ 4 := by
    calc (∑ i ∈ S, (A i + Aapprox i) ^ 2)
        ≤ ∑ i ∈ S, (2 * (A i) ^ 2 + 2 * (Aapprox i) ^ 2) :=
          Finset.sum_le_sum fun _ _ => add_sq_le_two_mul_add_sq _ _
      _ = 2 * (∑ i ∈ S, (A i) ^ 2) + 2 * (∑ i ∈ S, (Aapprox i) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * 1 + 2 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
            (mul_le_mul_of_nonneg_left hA_ap (by norm_num))
      _ = 4 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hstep3 : Real.sqrt (∑ i ∈ S, (A i - Aapprox i) ^ 2) *
      Real.sqrt (∑ i ∈ S, (A i + Aapprox i) ^ 2) ≤ ε * 2 :=
    mul_le_mul (Real.sqrt_le_iff.mpr ⟨hε, hdiff⟩)
      (hsqrt4 ▸ Real.sqrt_le_sqrt hadd_bd) (Real.sqrt_nonneg _) hε
  calc (π / 2) * (∑ i ∈ S, |(A i) ^ 2 - (Aapprox i) ^ 2| * W i)
      ≤ (π / 2) * (ε * 2) :=
        mul_le_mul_of_nonneg_left ((hstep1.trans hstep2).trans hstep3) hpi2_nn
    _ = π * ε := by ring

/-- **`ℓ²`-to-`ℓ¹` Head Coefficient Perturbation Bound**:
If `S : Finset (ℕ × (Fin mAux → ℕ))` contains all `(j, β)` with `j + ∑ r, β r ≤ N`,
and `Aapprox : ℕ × (Fin mAux → ℕ) → ℝ` approximates `hermiteSignCoeff Φ` on `S` with
`∑ jb ∈ S, (hermiteSignCoeff Φ jb - Aapprox jb)^2 ≤ ε^2` and `∑ jb ∈ S, (Aapprox jb)^2 ≤ 1`,
then `∑ m ∈ Finset.range (N + 1), |multiGaussianPolyCoeff Φ P m - cApprox m| ≤ π * ε`,
where `cApprox m = (π / 2) * ∑ jb ∈ S, (Aapprox jb)^2 * (P^jb.1 * (-X)^|jb.2|).coeff m`. -/
theorem sum_abs_multiGaussianPolyCoeff_sub_le {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0) (hP1 : polyL1Norm P ≤ 1)
    (N : ℕ) (S : Finset (ℕ × (Fin mAux → ℕ)))
    (hS : ∀ jb : ℕ × (Fin mAux → ℕ), jb.1 + (∑ r : Fin mAux, jb.2 r) ≤ N → jb ∈ S)
    (Aapprox : ℕ × (Fin mAux → ℕ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : (∑ jb ∈ S, (hermiteSignCoeff Φ jb - Aapprox jb) ^ 2) ≤ ε ^ 2)
    (hA_approx_bd : (∑ jb ∈ S, (Aapprox jb) ^ 2) ≤ 1) :
    (∑ m ∈ Finset.range (N + 1),
      |multiGaussianPolyCoeff Φ P m -
        (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 *
          (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff m|) ≤ π * ε := by
  have hpi2_pos : (0 : ℝ) < π / 2 := div_pos Real.pi_pos (by norm_num)
  have hA_bd : (∑ jb ∈ S, (hermiteSignCoeff Φ jb) ^ 2) ≤ 1 :=
    sum_le_hasSum S (fun _ _ => sq_nonneg _) (hasSum_hermiteSignCoeff_sq hΦ)
  let cTerm : (ℕ × (Fin mAux → ℕ)) → ℕ → ℝ := fun jb m =>
    (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff m
  have hpt : ∀ m ∈ Finset.range (N + 1),
      |multiGaussianPolyCoeff Φ P m -
        (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 * cTerm jb m| ≤
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| * |cTerm jb m| := by
    intro m hm
    rw [Finset.mem_range] at hm
    unfold multiGaussianPolyCoeff
    have hfin : (∑' jb : ℕ × (Fin mAux → ℕ), (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb m) =
        ∑ jb ∈ S, (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb m := by
      refine tsum_eq_sum fun jb hjb => ?_
      have hgt : m < jb.1 + ∑ r : Fin mAux, jb.2 r := by
        by_contra hle
        exact hjb (hS jb (Nat.le_trans (Nat.not_lt.mp hle) (Nat.le_of_lt_succ hm)))
      dsimp [cTerm]
      rw [mehlerTerm_coeff_eq_zero_of_lt hP0 jb.1 _ m hgt, mul_zero]
    change |(π / 2) * (∑' jb, (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb m) -
      (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 * cTerm jb m| ≤ _
    rw [hfin, ← mul_sub, abs_mul, abs_of_pos hpi2_pos]
    refine mul_le_mul_of_nonneg_left ?_ hpi2_pos.le
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun jb _ => ?_))
    rw [← sub_mul, abs_mul]
  have hswap : (∑ m ∈ Finset.range (N + 1),
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| * |cTerm jb m|) =
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| *
        (∑ m ∈ Finset.range (N + 1), |cTerm jb m|) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((π / 2) * ·) (Finset.sum_congr rfl fun jb _ => ?_)
    rw [Finset.mul_sum]
  refine ((Finset.sum_le_sum hpt).trans_eq hswap).trans ?_
  exact finset_weighted_sq_sub_le S (hermiteSignCoeff Φ) Aapprox
    (fun jb => ∑ m ∈ Finset.range (N + 1), |cTerm jb m|)
    hε hA_bd hA_approx_bd hdiff
    (fun jb _ => sum_range_abs_mehlerTerm_coeff_le hP1 (N + 1) jb.1 _)

/-- **Odd-Parity `ℓ²`-to-`ℓ¹` Head Error Bound Matching `realGrothendieckConstant_lt_of_mixtureBudgets`**:
For odd `Φ` (`Φ (-x) = -Φ x`) and `P` with `P.coeff 0 = 0`, `polyL1Norm P ≤ 1`, if `S` contains all
odd-total-degree indices `(j, β)` with `j + ∑ r, β r ≤ N + 1` (for odd `N`, equivalent to
`j + ∑ r, β r ≤ N`), then the exact `1 .. N + 1` head `ℓ¹` error charged by
`realGrothendieckConstant_lt_of_mixtureBudgets` satisfies
`∑ k ∈ Finset.range (N + 1), |multiGaussianPolyCoeff Φ P (k + 1) - cApprox (k + 1)| ≤ π * ε`. -/
theorem sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) (hoddΦ : ∀ x, Φ (-x) = -Φ x)
    {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0) (hP1 : polyL1Norm P ≤ 1)
    (N : ℕ) (S : Finset (ℕ × (Fin mAux → ℕ)))
    (hS : ∀ jb : ℕ × (Fin mAux → ℕ),
      Odd (jb.1 + ∑ r : Fin mAux, jb.2 r) → jb.1 + (∑ r : Fin mAux, jb.2 r) ≤ N + 1 → jb ∈ S)
    (Aapprox : ℕ × (Fin mAux → ℕ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : (∑ jb ∈ S, (hermiteSignCoeff Φ jb - Aapprox jb) ^ 2) ≤ ε ^ 2)
    (hA_approx_bd : (∑ jb ∈ S, (Aapprox jb) ^ 2) ≤ 1) :
    (∑ k ∈ Finset.range (N + 1),
      |multiGaussianPolyCoeff Φ P (k + 1) -
        (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 *
          (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff (k + 1)|) ≤ π * ε := by
  have hpi2_pos : (0 : ℝ) < π / 2 := div_pos Real.pi_pos (by norm_num)
  have hA_bd : (∑ jb ∈ S, (hermiteSignCoeff Φ jb) ^ 2) ≤ 1 :=
    sum_le_hasSum S (fun _ _ => sq_nonneg _) (hasSum_hermiteSignCoeff_sq hΦ)
  let cTerm : (ℕ × (Fin mAux → ℕ)) → ℕ → ℝ := fun jb m =>
    (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff m
  have hpt : ∀ k ∈ Finset.range (N + 1),
      |multiGaussianPolyCoeff Φ P (k + 1) -
        (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 * cTerm jb (k + 1)| ≤
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| * |cTerm jb (k + 1)| := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold multiGaussianPolyCoeff
    have hfin : (∑' jb : ℕ × (Fin mAux → ℕ), (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb (k + 1)) =
        ∑ jb ∈ S, (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb (k + 1) := by
      refine tsum_eq_sum fun jb hjb => ?_
      rcases Nat.even_or_odd (jb.1 + ∑ r : Fin mAux, jb.2 r) with hev | hodd
      · have hz : hermiteSignCoeff Φ jb = 0 := hermiteSignCoeff_eq_zero_of_even hΦ hoddΦ jb hev
        rw [hz, zero_pow two_ne_zero, zero_mul]
      · have hgt : k + 1 < jb.1 + ∑ r : Fin mAux, jb.2 r := by
          by_contra hle
          exact hjb (hS jb hodd (Nat.le_trans (Nat.not_lt.mp hle) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))))
        dsimp [cTerm]
        rw [mehlerTerm_coeff_eq_zero_of_lt hP0 jb.1 _ (k + 1) hgt, mul_zero]
    change |(π / 2) * (∑' jb, (hermiteSignCoeff Φ jb) ^ 2 * cTerm jb (k + 1)) -
      (π / 2) * ∑ jb ∈ S, (Aapprox jb) ^ 2 * cTerm jb (k + 1)| ≤ _
    rw [hfin, ← mul_sub, abs_mul, abs_of_pos hpi2_pos]
    refine mul_le_mul_of_nonneg_left ?_ hpi2_pos.le
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun jb _ => ?_))
    rw [← sub_mul, abs_mul]
  have hswap : (∑ k ∈ Finset.range (N + 1),
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| * |cTerm jb (k + 1)|) =
      (π / 2) * ∑ jb ∈ S, |(hermiteSignCoeff Φ jb) ^ 2 - (Aapprox jb) ^ 2| *
        (∑ k ∈ Finset.range (N + 1), |cTerm jb (k + 1)|) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((π / 2) * ·) (Finset.sum_congr rfl fun jb _ => ?_)
    rw [Finset.mul_sum]
  refine ((Finset.sum_le_sum hpt).trans_eq hswap).trans ?_
  exact finset_weighted_sq_sub_le S (hermiteSignCoeff Φ) Aapprox
    (fun jb => ∑ k ∈ Finset.range (N + 1), |cTerm jb (k + 1)|)
    hε hA_bd hA_approx_bd hdiff
    (fun jb _ => sum_range_succ_abs_mehlerTerm_coeff_le hP1 N jb.1 _)

/-! ## 4. Kronecker-Packed `Nat` Polynomial Arithmetic Soundness -/

/-- Decodes a Kronecker-packed `Nat` with `W`-bit unsigned limbs (`k = 0 .. N`) into a real
polynomial `∑_{k ≤ N} limb_k X^k`. -/
def polyOfNat (W N p : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.monomial k ((((p >>> (k * W)) &&& ((1 <<< W) - 1)) : ℕ) : ℝ)

lemma polyOfNat_eq_of_lt {W N p : ℕ} (hp : p < 2 ^ ((N + 1) * W)) :
    (p : ℝ) = ∑ k ∈ Finset.range (N + 1),
      ((((p >>> (k * W)) &&& ((1 <<< W) - 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (k * W) := by
  have hnat : p = ∑ k ∈ Finset.range (N + 1),
      ((p >>> (k * W)) &&& ((1 <<< W) - 1)) * 2 ^ (k * W) := by
    induction N generalizing p with
    | zero =>
        rw [zero_add, Finset.range_one, Finset.sum_singleton, zero_mul, Nat.shiftRight_zero,
          pow_zero, mul_one, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
        simp only [zero_add, one_mul] at hp
        exact (Nat.mod_eq_of_lt hp).symm
    | succ N ih =>
        rw [Finset.sum_range_succ']
        have hdiv : p / 2 ^ W < 2 ^ ((N + 1) * W) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc p < 2 ^ ((N + 1 + 1) * W) := hp
            _ = 2 ^ ((N + 1) * W + W) := by ring_nf
            _ = 2 ^ ((N + 1) * W) * 2 ^ W := by rw [pow_add]
        have hih := ih hdiv
        have hmod : p = (p / 2 ^ W) * 2 ^ W + p % 2 ^ W := (Nat.div_add_mod' p (2 ^ W)).symm
        have hshift_sum : ∀ k ∈ Finset.range (N + 1),
            (((p / 2 ^ W) >>> (k * W)) &&& ((1 <<< W) - 1)) * 2 ^ (k * W) * 2 ^ W =
            ((p >>> ((k + 1) * W)) &&& ((1 <<< W) - 1)) * 2 ^ ((k + 1) * W) := by
          intro k _
          rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add]
          have h1 : W + k * W = (k + 1) * W := by ring
          have h2 : 2 ^ (k * W) * 2 ^ W = 2 ^ ((k + 1) * W) := by
            rw [← pow_add]; congr 1; ring
          rw [h1, mul_assoc, h2]
        have h0 : ((p >>> (0 * W)) &&& ((1 <<< W) - 1)) * 2 ^ (0 * W) = p % 2 ^ W := by
          rw [zero_mul, Nat.shiftRight_zero, pow_zero, mul_one,
            Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
        rw [h0]
        calc p = (p / 2 ^ W) * 2 ^ W + p % 2 ^ W := hmod
          _ = (∑ k ∈ Finset.range (N + 1),
                (((p / 2 ^ W) >>> (k * W)) &&& ((1 <<< W) - 1)) * 2 ^ (k * W)) * 2 ^ W + p % 2 ^ W := by
              rw [← hih]
          _ = (∑ k ∈ Finset.range (N + 1),
                ((p >>> ((k + 1) * W)) &&& ((1 <<< W) - 1)) * 2 ^ ((k + 1) * W)) + p % 2 ^ W := by
              rw [Finset.sum_mul]
              congr 1
              exact Finset.sum_congr rfl hshift_sum
  exact_mod_cast hnat

end

end TruthMines.RealGrothendieckConstant
