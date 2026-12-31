module

public import TruthMines.Core.NumberTheory.Analytic.Waring.SingularIntegralDecay
public import TruthMines.Core.Analysis.BetaIntegral
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The exact Waring singular integral

The characteristic density of a kth power is convolved repeatedly.
Below the cutoff the convolution is the ordinary Dirichlet simplex
density, evaluated by the beta integral. Fourier inversion at those
points therefore recovers the full Gamma factor.
-/

@[expose] public section

open Complex MeasureTheory Set Filter ContinuousLinearMap
open scoped FourierTransform Convolution Topology

namespace TruthMines.Core.NumberTheory.Analytic

private noncomputable def powerDensity (r Z : ℝ) : ℝ → ℂ :=
  (Ioo 0 Z).indicator (fun y ↦ ((r * y ^ (r - 1) : ℝ) : ℂ))

private theorem integrable_powerDensity {r Z : ℝ} (hr : 0 < r) (hZ : 0 ≤ Z) :
    Integrable (powerDensity r Z) := by
  rw [powerDensity, integrable_indicator_iff measurableSet_Ioo]
  have h : IntegrableOn (fun x : ℝ ↦ r * x ^ (r - 1)) (Ioo 0 Z) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hZ).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < r - 1)).const_mul r)
  exact Complex.ofRealCLM.integrable_comp h

private theorem fourier_powerDensity {k : ℕ} (hk : 0 < k) {X : ℝ} (hX : 0 ≤ X)
    (β : ℝ) :
    𝓕 (powerDensity (1 / k) (X ^ k)) β = waringIntegral k X (-β) := by
  rw [Real.fourier_real_eq, waringIntegral_power_density hk hX, intervalIntegral.integral_of_le
    (pow_nonneg hX _), integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ Ioo 0 (X ^ k)
    · simp only [powerDensity, Set.indicator_of_mem hy]
      rw [show -(y * β) = -β * y by ring]
      simp [Complex.real_smul, Circle.smul_def, mul_comm]
    · simp [powerDensity, hy]

private noncomputable def powerConvolution (r Z : ℝ) : ℕ → ℝ → ℂ
  | 0 => powerDensity r Z
  | j + 1 => powerDensity r Z ⋆[mul ℂ ℂ] powerConvolution r Z j

private theorem integrable_powerConvolution {r Z : ℝ} (hr : 0 < r) (hZ : 0 ≤ Z)
    (j : ℕ) : Integrable (powerConvolution r Z j) := by
  induction j with
  | zero => exact integrable_powerDensity hr hZ
  | succ j ih =>
    exact (integrable_powerDensity hr hZ).integrable_convolution (mul ℂ ℂ) ih

private theorem powerConvolution_nonpos (r Z : ℝ) (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    powerConvolution r Z j x = 0 := by
  induction j generalizing x with
  | zero => simp [powerConvolution, powerDensity, Set.notMem_Ioo_of_le hx]
  | succ j ih =>
    rw [powerConvolution, convolution_def]
    have hzero (y : ℝ) : mul ℂ ℂ (powerDensity r Z y) (powerConvolution r Z j (x - y)) = 0 := by
      by_cases hy : 0 < y
      · rw [ih (by linarith : x - y ≤ 0)]; simp
      · simp [powerDensity, Set.notMem_Ioo_of_le (le_of_not_gt hy)]
    simp [hzero]

private theorem beta_scaled {r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) :
    (∫ y in Ioo 0 x, y ^ (r - 1) * (x - y) ^ (t - 1)) =
      x ^ (r + t - 1) * (Real.Gamma r * Real.Gamma t / Real.Gamma (r + t)) := by
  have hsub := intervalIntegral.integral_comp_mul_right
    (fun y : ℝ ↦ y ^ (r - 1) * (x - y) ^ (t - 1))
    (a := (0 : ℝ)) (b := 1) hx.ne'
  rw [zero_mul, one_mul, smul_eq_mul] at hsub
  have heq : (∫ y in (0 : ℝ)..1, (y * x) ^ (r - 1) * (x - y * x) ^ (t - 1)) =
      x ^ (r + t - 2) * ∫ y in (0 : ℝ)..1, y ^ (r - 1) * (1 - y) ^ (t - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    dsimp only
    rw [show x - y * x = (1-y) * x by ring, Real.mul_rpow hy.1.le hx.le,
      Real.mul_rpow (sub_nonneg.mpr hy.2.le) hx.le,
      show r + t - 2 = (r - 1) + (t - 1) by ring, Real.rpow_add hx]
    ring
  rw [heq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    TruthMines.Core.Analysis.BetaIntegral.real_betaIntegral_eq hr ht,
    intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo] at hsub
  rw [show r + t - 1 = (r + t - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < r+t)).ne']
  field_simp at hsub
  linear_combination -hsub

private noncomputable def densityConstant (r : ℝ) (j : ℕ) : ℝ :=
  (r * Real.Gamma r) ^ (j + 1) / Real.Gamma ((j + 1 : ℕ) * r)

private theorem densityConstant_zero {r : ℝ} (hr : 0 < r) : densityConstant r 0 = r := by
  simp [densityConstant, (Real.Gamma_pos_of_pos hr).ne']

private theorem densityConstant_succ {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r * densityConstant r j * (Real.Gamma r * Real.Gamma ((j + 1 : ℕ) * r) /
      Real.Gamma (r + (j + 1 : ℕ) * r)) = densityConstant r (j + 1) := by
  have hj : 0 < ((j + 1 : ℕ) : ℝ) * r := by positivity
  have he : r + ((j + 1 : ℕ) : ℝ) * r = ((j + 1 + 1 : ℕ) : ℝ) * r := by
    push_cast; ring
  unfold densityConstant
  rw [he, pow_succ]
  field_simp [(Real.Gamma_pos_of_pos hj).ne', (Real.Gamma_pos_of_pos (by positivity :
    0 < ((j+1+1 : ℕ) : ℝ) * r)).ne']
  ring

private theorem powerConvolution_eq {r Z : ℝ} (hr : 0 < r) (j : ℕ)
    {x : ℝ} (hx : x ∈ Ioo 0 Z) :
    powerConvolution r Z j x =
      ((densityConstant r j * x ^ (((j + 1 : ℕ) : ℝ) * r - 1) : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero =>
    rw [powerConvolution, powerDensity, Set.indicator_of_mem hx, densityConstant_zero hr]
    simp
  | succ j ih =>
    rw [powerConvolution, convolution_def]
    let t : ℝ := (j + 1 : ℕ) * r
    have ht : 0 < t := by dsimp [t]; positivity
    have hfun : (fun y ↦ mul ℂ ℂ (powerDensity r Z y)
        (powerConvolution r Z j (x - y))) =
        (Ioo 0 x).indicator (fun y ↦
          ((r * densityConstant r j * (y ^ (r - 1) * (x - y) ^ (t - 1)) : ℝ) : ℂ)) := by
      funext y
      by_cases hy : y ∈ Ioo 0 x
      · have hyZ : y ∈ Ioo 0 Z := ⟨hy.1, hy.2.trans hx.2⟩
        have hxyZ : x - y ∈ Ioo 0 Z := ⟨sub_pos.mpr hy.2, by linarith [hy.1, hx.2]⟩
        rw [Set.indicator_of_mem hy, powerDensity, Set.indicator_of_mem hyZ, ih hxyZ]
        simp only [ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul, t]
        congr 1
        ring
      · rw [Set.indicator_of_notMem hy]
        by_cases h : y ≤ 0
        · simp [powerDensity, Set.notMem_Ioo_of_le h]
        · have hyx : x ≤ y := by
            by_contra hxy; exact hy ⟨lt_of_not_ge h, lt_of_not_ge hxy⟩
          rw [powerConvolution_nonpos r Z j (sub_nonpos.mpr hyx)]
          simp
    rw [hfun, integral_indicator measurableSet_Ioo]
    have hcast : (∫ y in Ioo 0 x,
        ((r * densityConstant r j * (y ^ (r - 1) * (x - y) ^ (t - 1)) : ℝ) : ℂ)) =
        ((∫ y in Ioo 0 x,
          r * densityConstant r j * (y ^ (r - 1) * (x - y) ^ (t - 1)) : ℝ) : ℂ) :=
      integral_complex_ofReal (f := fun y ↦
        r * densityConstant r j * (y ^ (r - 1) * (x - y) ^ (t - 1)))
    rw [hcast, integral_const_mul, beta_scaled hr ht hx.1]
    have hpow : r + t - 1 = ((j + 1 + 1 : ℕ) : ℝ) * r - 1 := by
      dsimp [t]; push_cast; ring
    congr 1
    rw [← hpow]
    calc
      _ = (r * densityConstant r j *
          (Real.Gamma r * Real.Gamma t / Real.Gamma (r + t))) * x ^ (r+t-1) := by ring
      _ = _ := by rw [densityConstant_succ hr j]

private theorem fourier_powerConvolution {k : ℕ} (hk : 0 < k) {X : ℝ}
    (hX : 0 ≤ X) (j : ℕ) (β : ℝ) :
    𝓕 (powerConvolution (1 / k) (X ^ k) j) β =
      waringIntegral k X (-β) ^ (j + 1) := by
  have hr : 0 < (1 / (k : ℝ)) := by positivity
  induction j with
  | zero => simpa [powerConvolution] using fourier_powerDensity hk hX β
  | succ j ih =>
    rw [powerConvolution, Real.fourier_mul_convolution_eq
      (integrable_powerDensity hr (pow_nonneg hX k))
      (integrable_powerConvolution hr (pow_nonneg hX k) j), fourier_powerDensity hk hX, ih]
    exact (pow_succ' _ _).symm


theorem continuous_waringIntegral {k : ℕ} (hk : 0 < k) {X : ℝ} (hX : 0 ≤ X) :
    Continuous (waringIntegral k X) := by
  have hi := integrable_powerDensity (r := 1 / (k : ℝ)) (Z := X ^ k)
    (by positivity) (pow_nonneg hX k)
  have h : Continuous (𝓕 (powerDensity (1 / k) (X ^ k))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have he : waringIntegral k X = fun β ↦ 𝓕 (powerDensity (1 / k) (X ^ k)) (-β) := by
    funext β
    rw [fourier_powerDensity hk hX, neg_neg]
  rw [he]
  exact h.comp continuous_neg

private theorem interval_compl_eq (T : ℝ) : (Icc (-T) T)ᶜ = Iio (-T) ∪ Ioi T := by
  ext x
  simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
  grind

private theorem integrableOn_rpow_abs_tail {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ a) (Icc (-T) T)ᶜ := by
  have hpos := integrableOn_Ioi_rpow_of_lt ha hT
  have hneg := (MeasurePreserving.integrableOn_comp_preimage
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Homeomorph.neg ℝ).measurableEmbedding).2 hpos
  rw [interval_compl_eq, integrableOn_union]
  constructor
  · have h' : IntegrableOn (fun x : ℝ ↦ (-x) ^ a) (Iio (-T)) := by
      simpa [Function.comp_def] using hneg
    exact h'.congr_fun (fun x hx ↦ by
      rw [abs_of_neg (hx.trans (neg_lt_zero.mpr hT))]) measurableSet_Iio
  · exact hpos.congr_fun (fun x hx ↦ by
      simp only [abs_of_pos (hT.trans hx)]) measurableSet_Ioi

private theorem integral_rpow_abs_tail {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    (∫ x in (Icc (-T) T)ᶜ, |x| ^ a) = 2 * T ^ (a + 1) / (-a - 1) := by
  have hi := integrableOn_rpow_abs_tail ha hT
  rw [interval_compl_eq, integrableOn_union] at hi
  rw [interval_compl_eq, setIntegral_union ((show Disjoint (Iio (-T)) (Ioi T) from Set.disjoint_left.mpr fun x hx hx' ↦ by
    exfalso; linarith [show x < -T from hx, show T < x from hx'])) measurableSet_Ioi hi.1 hi.2]
  have hpos : (∫ x in Ioi T, |x| ^ a) = ∫ x in Ioi T, x ^ a := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (hT.trans hx)]
  have hneg : (∫ x in Iio (-T), |x| ^ a) = ∫ x in Ioi T, x ^ a := by
    rw [← integral_Iic_eq_integral_Iio]
    calc
      _ = ∫ x in Iic (-T), (-x) ^ a := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        simp only [abs_of_neg (hx.trans_lt (neg_lt_zero.mpr hT))]
      _ = _ := by simpa using integral_comp_neg_Iic (-T) (fun x : ℝ ↦ x ^ a)
  rw [hpos, hneg, integral_Ioi_rpow_of_lt ha hT]
  rw [show -a - 1 = -(a+1) by ring, div_neg]
  ring

/-- Absolute convergence of the singular integral whenever s > k. -/
theorem integrable_waringIntegral_pow {k s : ℕ} (hk : 0 < k) (hs : k < s)
    {X : ℝ} (hX : 0 ≤ X) :
    Integrable (fun β ↦ waringIntegral k X β ^ s) := by
  have hcont := (continuous_waringIntegral hk hX).pow s
  have hs' : ((s : ℝ) / k) > 1 := (one_lt_div (by exact_mod_cast hk)).mpr
    (by exact_mod_cast hs)
  let a : ℝ := -((s : ℝ) / k)
  have ha : a < -1 := by dsimp [a]; linarith
  have hpow (β : ℝ) (hβ : β ≠ 0) : ‖waringIntegral k X β ^ s‖ ≤ (3 : ℝ)^s * |β| ^ a := by
    rw [norm_pow, show a = (-(1 / (k : ℝ))) * (s : ℝ) by dsimp [a]; ring,
      Real.rpow_mul_natCast (abs_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_waringIntegral_le_rpow hk hX hβ) _
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union]
  refine ⟨hcont.integrableOn_Icc, ?_⟩
  refine ((integrableOn_rpow_abs_tail ha (show 0 < (1 : ℝ) by norm_num)).const_mul
    ((3 : ℝ)^s)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with β hβ
  exact hpow β (fun h ↦ hβ (by simp [h]))

/-- Quantitative tail bound for the full singular integral. -/
theorem waringIntegral_tail {k s : ℕ} (hk : 0 < k) (hs : k < s)
    {X T : ℝ} (hX : 0 ≤ X) (hT : 0 < T) (n : ℝ) :
    ‖∫ β in (Icc (-T) T)ᶜ, waringIntegral k X β ^ s * (𝐞 (-β*n) : ℂ)‖ ≤
      2 * (3 : ℝ)^s * T ^ (1 - (s : ℝ) / k) / ((s : ℝ) / k - 1) := by
  let a : ℝ := -((s : ℝ) / k)
  have hs' : ((s : ℝ) / k) > 1 := (one_lt_div (by exact_mod_cast hk)).mpr
    (by exact_mod_cast hs)
  have ha : a < -1 := by dsimp [a]; linarith
  have hi := integrable_waringIntegral_pow hk hs hX
  have hnorm : IntegrableOn (fun β ↦ ‖waringIntegral k X β ^ s * (𝐞 (-β*n) : ℂ)‖)
      (Icc (-T) T)ᶜ := by
    simpa [norm_mul] using hi.norm.integrableOn (s := (Icc (-T) T)ᶜ)
  calc
    _ ≤ ∫ β in (Icc (-T) T)ᶜ, ‖waringIntegral k X β ^ s * (𝐞 (-β*n) : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ β in (Icc (-T) T)ᶜ, (3 : ℝ)^s * |β| ^ a := by
      apply setIntegral_mono_on hnorm ((integrableOn_rpow_abs_tail ha hT).const_mul _)
        measurableSet_Icc.compl
      intro β hβ
      have hβ0 : β ≠ 0 := fun h ↦ hβ (by simp [h, hT.le])
      rw [norm_mul, Circle.norm_coe, mul_one, norm_pow,
        show a = (-(1 / (k : ℝ))) * (s : ℝ) by dsimp [a]; ring,
        Real.rpow_mul_natCast (abs_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_waringIntegral_le_rpow hk hX hβ0) _
    _ = _ := by
      rw [integral_const_mul, integral_rpow_abs_tail ha hT,
        show a + 1 = 1 - (s : ℝ) / k by dsimp [a]; ring,
        show -a - 1 = (s : ℝ)/k - 1 by dsimp [a]; ring]
      ring

/-- Full singular integral with the classical gamma factor at every positive
argument below the cutoff, not a truncated simplex proxy. -/
theorem waring_singular_integral {k s : ℕ} (hk : 0 < k) (hs : k < s)
    {X n : ℝ} (hX : 0 ≤ X) (hn : 0 < n) (hnX : n < X ^ k) :
    (∫ β : ℝ, waringIntegral k X β ^ s * (𝐞 (-β*n) : ℂ)) =
      ((Real.Gamma (1 + 1 / (k : ℝ)) ^ s / Real.Gamma ((s : ℝ) / k) *
        n ^ ((s : ℝ) / k - 1) : ℝ) : ℂ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let r : ℝ := 1 / k
  let f := powerConvolution r (X ^ k) j
  have hr : 0 < r := by dsimp [r]; positivity
  have hf := integrable_powerConvolution hr (pow_nonneg hX k) j
  have hF : 𝓕 f = fun β ↦ waringIntegral k X (-β) ^ (j+1) :=
    funext (fourier_powerConvolution hk hX j)
  have hFi : Integrable (𝓕 f) := by
    rw [hF]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.2
        (integrable_waringIntegral_pow hk hs hX)
  have hFc : ContinuousAt f n := by
    have hloc : f =ᶠ[𝓝 n] fun x ↦
        ((densityConstant r j * x ^ (((j + 1 : ℕ) : ℝ) * r - 1) : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds hn hnX] with x hx
      exact powerConvolution_eq hr j hx
    have hcont : ContinuousAt (fun x : ℝ ↦
        ((densityConstant r j * x ^ (((j + 1 : ℕ) : ℝ) * r - 1) : ℝ) : ℂ)) n := by
      apply continuous_ofReal.continuousAt.comp
      exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hn.ne'))
    exact hcont.congr_of_eventuallyEq hloc
  have hInv := hf.fourier_fourierInv_eq hFi hFc
  have hInvFun : 𝓕⁻ f = fun β ↦ waringIntegral k X β ^ (j+1) := by
    funext β
    simp [Real.fourierInv_eq_fourier_neg, hF]
  have heq : (∫ β : ℝ, waringIntegral k X β ^ (j+1) * (𝐞 (-β*n) : ℂ)) =
      𝓕 (𝓕⁻ f) n := by
    rw [hInvFun, Real.fourier_real_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun β ↦ by
      simp [Circle.smul_def, mul_comm]
  rw [heq, hInv, powerConvolution_eq hr j ⟨hn, hnX⟩]
  congr 1
  unfold densityConstant r
  rw [add_comm 1, Real.Gamma_add_one (by positivity : (1 / (k : ℝ)) ≠ 0)]
  simp [div_eq_mul_inv, mul_assoc]

end TruthMines.Core.NumberTheory.Analytic
