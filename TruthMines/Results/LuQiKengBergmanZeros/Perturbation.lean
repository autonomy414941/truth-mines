module

public import TruthMines.Results.LuQiKengBergmanZeros.RadialKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hilbert-Space Perturbation Formula and First-Variation Reduction (Lemma 2.4, Lemma 3.1, Prop. 4.1)

This module proves:

1. `weightedKernel_perturbation` (Lemma 2.4): for Hartogs weights `φ₀, φ₁` satisfying
   `c * φ₀ ≤ φ₁ ≤ φ₀` on `𝔻` with `0 < c ≤ 1`,
   `‖k₁(p, q) - k₀(p, q) - ∫_𝔻 k₀(p, z) k₀(z, q) (φ₀² - φ₁²) dm‖ ≤ ((1 - c²)/c²) ‖k₀(·,p)‖_{L²(ν)} ‖k₀(·,q)‖_{L²(ν)}`.
2. `hPert` and its geometric bounds (Lemma 3.1): `fiberRadius a e = radialWeight - hPert a e`,
   `0 ≤ hPert a e z ≤ e * max (a - ‖z‖) 0 ≤ a * e * radialWeight z`, and `hPert a e z = 0` for
   `a ≤ ‖z‖`.
3. `perturbation_reduction_bound` and `perturbation_reduction_three_quarters` (Proposition 4.1):
   for `0 < e ≤ 1/4`, `a = 3/4`, and `x_e = 1 - e^2`,
   `|(weightedKernel (fiberRadius (3/4) e) x_e (-x_e)).re - firstVariationL (3/4) e| ≤ 41416728 * e^2`.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real ENNReal

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Part 1: Abstract Hilbert-space perturbation formula (Lemma 2.4) -/

/-- Nonnegative difference density `(2π)⁻¹ (φ₀(z)² - φ₁(z)²)` on `unitDisk`. -/
noncomputable def diffDensity (φ₀ φ₁ : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  unitDisk.indicator (fun z ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2))) z

lemma measurable_diffDensity {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (hφ₁ : IsHartogsWeight φ₁) :
    Measurable (diffDensity φ₀ φ₁) := by
  apply measurable_indicator_of_continuousOn isOpen_unitDisk
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul ((hφ₀.continuousOn.pow 2).sub (hφ₁.continuousOn.pow 2)))

lemma diffDensity_ne_top (φ₀ φ₁ : ℂ → ℝ) (z : ℂ) : diffDensity φ₀ φ₁ z ≠ ⊤ := by
  by_cases hz : z ∈ unitDisk <;> simp [diffDensity, hz]

/-- The difference measure `ν = (φ₀² - φ₁²) dm` on `unitDisk`. -/
noncomputable def diffMeasure (φ₀ φ₁ : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict unitDisk).withDensity (diffDensity φ₀ φ₁)

lemma weightedDiskMeasure_eq_add_diffMeasure {φ₀ φ₁ : ℂ → ℝ}
    (_hφ₀ : IsHartogsWeight φ₀) (hφ₁ : IsHartogsWeight φ₁)
    (hle : ∀ z ∈ unitDisk, φ₁ z ≤ φ₀ z) :
    weightedDiskMeasure φ₀ = weightedDiskMeasure φ₁ + diffMeasure φ₀ φ₁ := by
  unfold weightedDiskMeasure diffMeasure
  rw [← MeasureTheory.withDensity_add_left (measurable_weightDensity hφ₁)]
  congr 1
  ext z
  by_cases hz : z ∈ unitDisk
  · simp only [Pi.add_apply, weightDensity, diffDensity, Set.indicator_of_mem hz]
    have h0 : 0 ≤ φ₁ z := (hφ₁.pos z hz).le
    have h1 : φ₁ z ^ 2 ≤ φ₀ z ^ 2 := by nlinarith [hle z hz]
    rw [← ENNReal.ofReal_add (by positivity) (by nlinarith [inv_nonneg.mpr (show 0 ≤ 2 * Real.pi by positivity)])]
    congr 1; ring
  · simp [weightDensity, diffDensity, hz]

lemma integral_diffMeasure {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (hφ₁ : IsHartogsWeight φ₁)
    (hle : ∀ z ∈ unitDisk, φ₁ z ≤ φ₀ z) (g : ℂ → ℂ) :
    ∫ z, g z ∂(diffMeasure φ₀ φ₁) =
      ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2) : ℝ) • g z := by
  rw [diffMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_diffDensity hφ₀ hφ₁)
      (Filter.Eventually.of_forall fun z ↦ (diffDensity_ne_top φ₀ φ₁ z).lt_top)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitDisk (fun z hz ↦ ?_)
  have h1 : φ₁ z ^ 2 ≤ φ₀ z ^ 2 := by nlinarith [hle z hz, hφ₀.pos z hz, hφ₁.pos z hz]
  have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2) := by
    have : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    nlinarith
  simp only [diffDensity, Set.indicator_of_mem hz, ENNReal.toReal_ofReal hnonneg]

lemma integral_diffMeasure_real {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (hφ₁ : IsHartogsWeight φ₁)
    (hle : ∀ z ∈ unitDisk, φ₁ z ≤ φ₀ z) (g : ℂ → ℝ) :
    ∫ z, g z ∂(diffMeasure φ₀ φ₁) =
      ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2)) * g z := by
  rw [diffMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_diffDensity hφ₀ hφ₁)
      (Filter.Eventually.of_forall fun z ↦ (diffDensity_ne_top φ₀ φ₁ z).lt_top)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitDisk (fun z hz ↦ ?_)
  have h1 : φ₁ z ^ 2 ≤ φ₀ z ^ 2 := by nlinarith [hle z hz, hφ₀.pos z hz, hφ₁.pos z hz]
  have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  simp only [diffDensity, Set.indicator_of_mem hz, ENNReal.toReal_ofReal hnonneg, smul_eq_mul]

lemma diffMeasure_le_smul {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (_hφ₁ : IsHartogsWeight φ₁)
    {c : ℝ} (hc0 : 0 < c) (hdom : ∀ z ∈ unitDisk, c * φ₀ z ≤ φ₁ z ∧ φ₁ z ≤ φ₀ z) :
    diffMeasure φ₀ φ₁ ≤ ENNReal.ofReal (1 - c ^ 2) • weightedDiskMeasure φ₀ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, diffMeasure, weightedDiskMeasure,
    MeasureTheory.withDensity_apply _ hs, MeasureTheory.withDensity_apply _ hs,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono_ae' hs ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz _
  simp only [diffDensity, weightDensity, Set.indicator_of_mem hz]
  have hc_le_one : c ≤ 1 := by
    have h1 := (hdom z hz).1.trans (hdom z hz).2
    have hpos := hφ₀.pos z hz
    nlinarith
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  rw [← ENNReal.ofReal_mul h1c]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : c ^ 2 * φ₀ z ^ 2 ≤ φ₁ z ^ 2 := by
    have h1 := (hdom z hz).1
    have hpos := hφ₀.pos z hz
    have hsq1 : (c * φ₀ z) ^ 2 ≤ φ₁ z ^ 2 := by nlinarith [mul_pos hc0 hpos]
    linarith [mul_pow c (φ₀ z) 2]
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2)
      ≤ (2 * Real.pi)⁻¹ * ((1 - c ^ 2) * φ₀ z ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hpi; linarith
    _ = (1 - c ^ 2) * ((2 * Real.pi)⁻¹ * φ₀ z ^ 2) := by ring

lemma weightedDiskMeasure_le_weightedDiskMeasure {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (hφ₁ : IsHartogsWeight φ₁)
    (hle : ∀ z ∈ unitDisk, φ₁ z ≤ φ₀ z) :
    weightedDiskMeasure φ₁ ≤ weightedDiskMeasure φ₀ := by
  rw [weightedDiskMeasure_eq_add_diffMeasure hφ₀ hφ₁ hle]
  exact Measure.le_add_right le_rfl

lemma smul_weightedDiskMeasure_le {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (_hφ₁ : IsHartogsWeight φ₁)
    {c : ℝ} (hc0 : 0 < c) (hlow : ∀ z ∈ unitDisk, c * φ₀ z ≤ φ₁ z) :
    ENNReal.ofReal (c ^ 2) • weightedDiskMeasure φ₀ ≤ weightedDiskMeasure φ₁ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, weightedDiskMeasure, weightedDiskMeasure,
    MeasureTheory.withDensity_apply _ hs, MeasureTheory.withDensity_apply _ hs,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono_ae' hs ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz _
  simp only [weightDensity, Set.indicator_of_mem hz]
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : c ^ 2 * φ₀ z ^ 2 ≤ φ₁ z ^ 2 := by
    have h1 := hlow z hz
    have hpos := hφ₀.pos z hz
    have hsq1 : (c * φ₀ z) ^ 2 ≤ φ₁ z ^ 2 := by nlinarith [mul_pos hc0 hpos]
    linarith [mul_pow c (φ₀ z) 2]
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc c ^ 2 * ((2 * Real.pi)⁻¹ * φ₀ z ^ 2)
      = (2 * Real.pi)⁻¹ * (c ^ 2 * φ₀ z ^ 2) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * φ₁ z ^ 2 := mul_le_mul_of_nonneg_left hsq hpi

/-- **Lemma 2.4 (Neumann perturbation formula for weighted Bergman kernels)**. -/
theorem weightedKernel_perturbation {φ₀ φ₁ : ℂ → ℝ}
    (hφ₀ : IsHartogsWeight φ₀) (hφ₁ : IsHartogsWeight φ₁)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdom : ∀ z ∈ unitDisk, c * φ₀ z ≤ φ₁ z ∧ φ₁ z ≤ φ₀ z)
    {p q : ℂ} (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) :
    ‖weightedKernel φ₁ p q - weightedKernel φ₀ p q -
      ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2) : ℝ) •
        (weightedKernel φ₀ p z * weightedKernel φ₀ z q)‖ ≤
      ((1 - c ^ 2) / c ^ 2) *
        Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2)) *
          ‖weightedKernel φ₀ z p‖ ^ 2) *
        Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2)) *
          ‖weightedKernel φ₀ z q‖ ^ 2) := by
  have hle : ∀ z ∈ unitDisk, φ₁ z ≤ φ₀ z := fun z hz ↦ (hdom z hz).2
  have hlow : ∀ z ∈ unitDisk, c * φ₀ z ≤ φ₁ z := fun z hz ↦ (hdom z hz).1
  let θ : ℝ := 1 - c ^ 2
  have hθ0 : 0 ≤ θ := by simp only [θ]; nlinarith
  have hθ1 : θ < 1 := by simp only [θ]; nlinarith
  have h1θ : 1 - θ = c ^ 2 := by simp only [θ]; ring
  let μ₀ := weightedDiskMeasure φ₀
  let μ₁ := weightedDiskMeasure φ₁
  let ν := diffMeasure φ₀ φ₁
  have hμ_add : μ₀ = μ₁ + ν := weightedDiskMeasure_eq_add_diffMeasure hφ₀ hφ₁ hle
  have hν_le : ν ≤ ENNReal.ofReal θ • μ₀ := diffMeasure_le_smul hφ₀ hφ₁ hc0 hdom
  have hμ₁_le : μ₁ ≤ μ₀ := weightedDiskMeasure_le_weightedDiskMeasure hφ₀ hφ₁ hle
  have hμ₀_le : ENNReal.ofReal (c ^ 2) • μ₀ ≤ μ₁ := smul_weightedDiskMeasure_le hφ₀ hφ₁ hc0 hlow
  let : CompleteSpace (weightedSubspace φ₀) := (weightedSubspace_isClosed hφ₀).completeSpace_coe
  let : CompleteSpace (weightedSubspace φ₁) := (weightedSubspace_isClosed hφ₁).completeSpace_coe
  -- Helper: any g ∈ H₀ lies in L²(ν) with ‖g‖_{L²(ν)} ≤ √θ ‖g‖_{H₀}
  have hmem_ν : ∀ g : weightedSubspace φ₀, MemLp (weightedRepFun g) 2 ν ∧
      eLpNorm (weightedRepFun g) 2 ν ≤ ENNReal.ofReal (Real.sqrt θ) * eLpNorm (g.1 : ℂ → ℂ) 2 μ₀ := by
    intro g
    have heLp : eLpNorm (weightedRepFun g) 2 ν ≤
        ENNReal.ofReal (Real.sqrt θ) * eLpNorm (g.1 : ℂ → ℂ) 2 μ₀ := by
      by_cases hθ_eq : θ = 0
      · have hν0 : ν = 0 := by
          refine le_antisymm ?_ bot_le
          simpa [hθ_eq] using hν_le
        simp [hν0]
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_eq)
        calc
          eLpNorm (weightedRepFun g) 2 ν
            ≤ eLpNorm (weightedRepFun g) 2 (ENNReal.ofReal θ • μ₀) :=
              eLpNorm_mono_measure _ hν_le
          _ = ENNReal.ofReal θ ^ (1 / (2 : ENNReal).toReal) * eLpNorm (weightedRepFun g) 2 μ₀ := by
              rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hθ_pos).ne']
              simp [one_div, smul_eq_mul]
          _ = ENNReal.ofReal (Real.sqrt θ) * eLpNorm (g.1 : ℂ → ℂ) 2 μ₀ := by
              rw [eLpNorm_congr_ae (weightedRepFun_ae_eq g).symm]
              congr 1
              rw [ENNReal.ofReal_rpow_of_nonneg hθ0 (by positivity)]
              congr 1
              norm_num [Real.sqrt_eq_rpow]
    refine ⟨?_, heLp⟩
    rw [MemLp]
    exact heLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp g.1))
  -- Bounded inclusion J : H₀ →L[ℂ] L²(ν)
  let J_fun : weightedSubspace φ₀ → Lp ℂ 2 ν := fun g ↦ (hmem_ν g).1.toLp (weightedRepFun g)
  have hJ_fun_ae : ∀ g : weightedSubspace φ₀, (J_fun g : ℂ → ℂ) =ᵐ[ν] weightedRepFun g :=
    fun g ↦ MemLp.coeFn_toLp _
  have hJ_norm : ∀ g : weightedSubspace φ₀, ‖J_fun g‖ ≤ Real.sqrt θ * ‖g‖ := by
    intro g
    rw [Lp.norm_def, eLpNorm_congr_ae (hJ_fun_ae g)]
    have h1 := (hmem_ν g).2
    have h2 : (eLpNorm (weightedRepFun g) 2 ν).toReal ≤
        (ENNReal.ofReal (Real.sqrt θ) * eLpNorm (g.1 : ℂ → ℂ) 2 μ₀).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g.1)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg θ), ← Lp.norm_def] at h2
    exact h2
  have hae_ν_unitDisk : ∀ᵐ z ∂ν, z ∈ unitDisk := by
    have h1 : ∀ᵐ z ∂μ₀, z ∈ unitDisk :=
      (ae_weightedDiskMeasure_iff hφ₀).mpr (ae_restrict_mem measurableSet_unitDisk)
    have h2 : ν {z | z ∉ unitDisk} = 0 := by
      have hμ0 : μ₀ {z | z ∉ unitDisk} = 0 := by simpa [ae_iff] using h1
      have hle' := hν_le {z | z ∉ unitDisk}
      rw [Measure.smul_apply, smul_eq_mul, hμ0, mul_zero] at hle'
      exact le_antisymm hle' bot_le
    simpa [ae_iff] using h2
  let J : weightedSubspace φ₀ →L[ℂ] Lp ℂ 2 ν :=
    LinearMap.mkContinuous
      { toFun := J_fun
        map_add' := fun g h ↦ by
          apply Lp.ext
          filter_upwards [hJ_fun_ae (g + h), Lp.coeFn_add (J_fun g) (J_fun h), hJ_fun_ae g, hJ_fun_ae h,
            hae_ν_unitDisk] with z h1 h2 h3 h4 hz
          rw [h1, h2, Pi.add_apply, h3, h4, weightedRepFun_add hφ₀ g h hz]
        map_smul' := fun r g ↦ by
          apply Lp.ext
          filter_upwards [hJ_fun_ae (r • g), Lp.coeFn_smul r (J_fun g), hJ_fun_ae g,
            hae_ν_unitDisk] with z h1 h2 h3 hz
          simp [h1, h2, h3, weightedRepFun_smul hφ₀ r g hz] }
      (Real.sqrt θ) hJ_norm
  have hJ_ae : ∀ g : weightedSubspace φ₀, (J g : ℂ → ℂ) =ᵐ[ν] weightedRepFun g := hJ_fun_ae
  have hJ_opNorm : ‖J‖ ≤ Real.sqrt θ :=
    ContinuousLinearMap.opNorm_le_bound J (Real.sqrt_nonneg θ) hJ_norm
  -- Self-adjoint operator T = J† ∘ J on H₀
  let T : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀ := (ContinuousLinearMap.adjoint J).comp J
  have hT_inner_left : ∀ g h : weightedSubspace φ₀, inner ℂ (T g) h = inner ℂ (J g) (J h) := by
    intro g h
    exact ContinuousLinearMap.adjoint_inner_left J h (J g)
  have hT_inner_right : ∀ g h : weightedSubspace φ₀, inner ℂ g (T h) = inner ℂ (J g) (J h) := by
    intro g h
    exact ContinuousLinearMap.adjoint_inner_right J g (J h)
  have hT_opNorm : ‖T‖ ≤ θ := by
    calc
      ‖T‖ ≤ ‖ContinuousLinearMap.adjoint J‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖J‖ * ‖J‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ Real.sqrt θ * Real.sqrt θ := mul_le_mul hJ_opNorm hJ_opNorm (norm_nonneg J) (Real.sqrt_nonneg _)
      _ = θ := Real.mul_self_sqrt hθ0
  have hT_apply_le : ∀ g : weightedSubspace φ₀, ‖T g‖ ≤ Real.sqrt θ * ‖J g‖ := by
    intro g
    calc
      ‖T g‖ = ‖ContinuousLinearMap.adjoint J (J g)‖ := rfl
      _ ≤ ‖ContinuousLinearMap.adjoint J‖ * ‖J g‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖J‖ * ‖J g‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ Real.sqrt θ * ‖J g‖ := mul_le_mul_of_nonneg_right hJ_opNorm (norm_nonneg _)
  -- Invertibility of I - T via Units.oneSub
  let u : (weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀)ˣ :=
    Units.oneSub T (lt_of_le_of_lt hT_opNorm hθ1)
  let S : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀ := ↑u⁻¹
  have hS_left : S * (1 - T) = 1 := by
    have := u.inv_mul
    rwa [Units.val_oneSub] at this
  have hS_right : (1 - T) * S = 1 := by
    have := u.mul_inv
    rwa [Units.val_oneSub] at this
  have hS_left_app : ∀ g : weightedSubspace φ₀, S (g - T g) = g := fun g ↦ by
    have := congr_arg (fun A : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀ ↦ A g) hS_left
    simpa [ContinuousLinearMap.mul_def] using this
  have hS_right_app : ∀ g : weightedSubspace φ₀, S g - T (S g) = g := fun g ↦ by
    have := congr_arg (fun A : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀ ↦ A g) hS_right
    simpa [ContinuousLinearMap.mul_def] using this
  have hS_opNorm : ‖S‖ ≤ (1 - θ)⁻¹ := by
    have hSeq : S = 1 + S * T := by
      refine ContinuousLinearMap.ext fun g ↦ ?_
      have h1 := hS_left_app g
      rw [map_sub] at h1
      change S g = g + S (T g)
      exact eq_add_of_sub_eq h1
    have hle1 : ‖S‖ ≤ 1 + ‖S‖ * θ := by
      calc ‖S‖ = ‖(1 : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀) + S * T‖ := congr_arg norm hSeq
        _ ≤ ‖(1 : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀)‖ + ‖S * T‖ :=
            norm_add_le (1 : weightedSubspace φ₀ →L[ℂ] weightedSubspace φ₀) (S * T)
        _ ≤ 1 + ‖S‖ * ‖T‖ := add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le S T)
        _ ≤ 1 + ‖S‖ * θ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hT_opNorm (norm_nonneg S))
    have h1θ_pos : 0 < 1 - θ := by linarith
    have hmul : (1 - θ) * ‖S‖ ≤ 1 := by linarith
    have hres := (le_inv_mul_iff₀ h1θ_pos).mpr hmul
    rwa [mul_one] at hres
  have hS_app_expand : ∀ g : weightedSubspace φ₀, S g = g + T g + T (S (T g)) := by
    intro g
    have h1 : S g - g = T (S g) := sub_eq_of_eq_add' (eq_add_of_sub_eq (hS_right_app g))
    have h2 : S g - g = S (T g) := by
      have h := hS_left_app g
      rw [map_sub] at h
      exact sub_eq_of_eq_add' (eq_add_of_sub_eq h)
    have h3 : S g = g + T (g + S (T g)) := by
      have hSg : S g = g + S (T g) := eq_add_of_sub_eq (by rw [← map_sub]; exact hS_left_app g)
      calc S g = g + T (S g) := eq_add_of_sub_eq' h1
        _ = g + T (g + S (T g)) := by rw [hSg]
    rw [h3, map_add, add_assoc]
  -- Map ι : H₀ → H₁ preserving the holomorphic representative
  have hmem_μ₁ : ∀ g : weightedSubspace φ₀, MemLp (weightedRepFun g) 2 μ₁ := by
    intro g
    have hg0 : MemLp (weightedRepFun g) 2 μ₀ := (Lp.memLp g.1).ae_eq (weightedRepFun_ae_eq g)
    rw [MemLp] at hg0 ⊢
    exact (eLpNorm_mono_measure _ hμ₁_le).trans_lt hg0
  let ι : weightedSubspace φ₀ → weightedSubspace φ₁ :=
    fun g ↦ toWeightedSubspace (weightedRepFun g) (weightedRepFun_differentiableOn g) (hmem_μ₁ g)
  have hι_rep : ∀ g : weightedSubspace φ₀, ∀ z ∈ unitDisk, weightedRepFun (ι g) z = weightedRepFun g z :=
    fun g _ hz ↦ weightedRepFun_toWeightedSubspace hφ₁ _ _ hz
  have hι_surj : Function.Surjective ι := by
    intro h
    have hh1 : MemLp (weightedRepFun h) 2 μ₁ := (Lp.memLp h.1).ae_eq (weightedRepFun_ae_eq h)
    have hh0 : MemLp (weightedRepFun h) 2 μ₀ := by
      rw [MemLp] at hh1 ⊢
      have h1 : eLpNorm (weightedRepFun h) 2 (ENNReal.ofReal (c ^ 2) • μ₀) ≤
          eLpNorm (weightedRepFun h) 2 μ₁ := eLpNorm_mono_measure _ hμ₀_le
      have hc2_ne : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc0)).ne'
      rw [eLpNorm_smul_measure_of_ne_zero hc2_ne, smul_eq_mul] at h1
      have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ 2) ^ (1 / (2 : ℝ≥0∞)).toReal := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by positivity)]
        exact ENNReal.ofReal_pos.mpr (by positivity)
      by_contra htop
      push Not at htop
      have htop' : eLpNorm (weightedRepFun h) 2 μ₀ = ⊤ := top_unique htop
      rw [htop', ENNReal.mul_top hc_pos.ne'] at h1
      exact lt_irrefl ⊤ (h1.trans_lt hh1)
    let g : weightedSubspace φ₀ :=
      toWeightedSubspace (weightedRepFun h) (weightedRepFun_differentiableOn h) hh0
    refine ⟨g, ?_⟩
    apply Subtype.ext; apply Lp.ext
    filter_upwards [(ae_weightedDiskMeasure_iff hφ₁).mpr (ae_restrict_mem measurableSet_unitDisk),
      weightedRepFun_ae_eq (ι g), weightedRepFun_ae_eq h] with z hz h1 h2
    rw [h1, h2, hι_rep g z hz, weightedRepFun_toWeightedSubspace hφ₀ _ hh0 hz]
  -- Inner product splitting: inner ℂ g h = inner ℂ (ι g) (ι h) + inner ℂ (J g) (J h)
  have hinner_split : ∀ g h : weightedSubspace φ₀,
      inner ℂ (ι g) (ι h) = inner ℂ ((1 - T) g) h := by
    intro g h
    have hsplit : inner ℂ g h = inner ℂ (ι g) (ι h) + inner ℂ (J g) (J h) := by
      change inner ℂ g.1 h.1 = inner ℂ (ι g).1 (ι h).1 + inner ℂ (J g) (J h)
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      have h0 : ∫ z, inner ℂ (g.1 z) (h.1 z) ∂μ₀ =
          ∫ z, starRingEnd ℂ (weightedRepFun g z) * weightedRepFun h z ∂μ₀ := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [weightedRepFun_ae_eq g, weightedRepFun_ae_eq h] with z hg hh
        rw [hg, hh, RCLike.inner_apply']
      have h1 : ∫ z, inner ℂ ((ι g).1 z) ((ι h).1 z) ∂μ₁ =
          ∫ z, starRingEnd ℂ (weightedRepFun g z) * weightedRepFun h z ∂μ₁ := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [(ae_weightedDiskMeasure_iff hφ₁).mpr (ae_restrict_mem measurableSet_unitDisk),
          weightedRepFun_ae_eq (ι g), weightedRepFun_ae_eq (ι h)] with z hz hg hh
        rw [hg, hh, hι_rep g z hz, hι_rep h z hz, RCLike.inner_apply']
      have h2 : ∫ z, inner ℂ ((J g) z) ((J h) z) ∂ν =
          ∫ z, starRingEnd ℂ (weightedRepFun g z) * weightedRepFun h z ∂ν := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hJ_ae g, hJ_ae h] with z hg hh
        rw [hg, hh, RCLike.inner_apply']
      rw [h0, h1, h2]
      have hint0 : Integrable (fun z ↦ starRingEnd ℂ (weightedRepFun g z) * weightedRepFun h z) μ₀ := by
        refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g.1 h.1).congr ?_
        filter_upwards [weightedRepFun_ae_eq g, weightedRepFun_ae_eq h] with z hg hh
        rw [hg, hh, RCLike.inner_apply']
      rw [hμ_add] at hint0 ⊢
      exact MeasureTheory.integral_add_measure hint0.left_of_add_measure hint0.right_of_add_measure
    change inner ℂ (ι g) (ι h) = inner ℂ (g - T g) h
    rw [inner_sub_left, hT_inner_left g h]
    linear_combination -hsplit
  -- Identify k_{1,q} = ι (S k_{0,q})
  let k0p : weightedSubspace φ₀ := weightedKernelFun φ₀ hφ₀ p hp
  let k0q : weightedSubspace φ₀ := weightedKernelFun φ₀ hφ₀ q hq
  have hk1q_eq : weightedKernelFun φ₁ hφ₁ q hq = ι (S k0q) := by
    apply ext_inner_right ℂ
    intro h
    rcases hι_surj h with ⟨g, rfl⟩
    rw [inner_weightedKernelFun hφ₁ hq (ι g), hι_rep g q hq, hinner_split (S k0q) g]
    have hcomp : (1 - T) (S k0q) = k0q := hS_right_app k0q
    rw [hcomp, inner_weightedKernelFun hφ₀ hq g]
  -- Evaluate k₁(p, q) using S = 1 + T + T S T
  have hk1_decomp : weightedKernel φ₁ p q =
      weightedKernel φ₀ p q + inner ℂ (J k0p) (J k0q) + inner ℂ (T k0p) (S (T k0q)) := by
    rw [weightedKernel_eq hφ₁ hp hq, hk1q_eq, hι_rep (S k0q) p hp,
      ← inner_weightedKernelFun hφ₀ hp (S k0q)]
    rw [hS_app_expand k0q, inner_add_right, inner_add_right, ← weightedKernel_eq_inner hφ₀ hp hq,
      hT_inner_right k0p k0q]
    congr 1
    rw [hT_inner_right k0p (S (T k0q)), ← hT_inner_left k0p (S (T k0q))]
  -- Identify inner ℂ (J k0p) (J k0q) with the explicit integral
  have hJ_inner_eq : inner ℂ (J k0p) (J k0q) =
      ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2) : ℝ) •
        (weightedKernel φ₀ p z * weightedKernel φ₀ z q) := by
    rw [MeasureTheory.L2.inner_def]
    have hae_eq : (fun z ↦ inner ℂ ((J k0p) z) ((J k0q) z)) =ᵐ[ν]
        fun z ↦ weightedKernel φ₀ p z * weightedKernel φ₀ z q := by
      filter_upwards [hae_ν_unitDisk, hJ_ae k0p, hJ_ae k0q] with z hz h1 h2
      rw [h1, h2, RCLike.inner_apply', ← weightedKernel_eq hφ₀ hz hp, ← weightedKernel_eq hφ₀ hz hq,
        ← weightedKernel_conj_symm φ₀ p z]
    rw [MeasureTheory.integral_congr_ae hae_eq, integral_diffMeasure hφ₀ hφ₁ hle]
  -- Identify ‖J k0p‖ and ‖J k0q‖ with the square roots of the explicit integrals
  have hJ_norm_eq : ∀ {r : ℂ} (hr : r ∈ unitDisk),
      ‖J (weightedKernelFun φ₀ hφ₀ r hr)‖ =
        Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2)) *
          ‖weightedKernel φ₀ z r‖ ^ 2) := by
    intro r hr
    let k0r := weightedKernelFun φ₀ hφ₀ r hr
    have hsq : ‖J k0r‖ ^ 2 =
        ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2)) * ‖weightedKernel φ₀ z r‖ ^ 2 := by
      have h1 : (inner ℂ (J k0r) (J k0r)).re = ‖J k0r‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (J k0r)
      rw [← h1, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (J k0r) (J k0r))]
      have hae_sq : (fun z ↦ Complex.reCLM (inner ℂ ((J k0r) z) ((J k0r) z))) =ᵐ[ν]
          fun z ↦ ‖weightedKernel φ₀ z r‖ ^ 2 := by
        filter_upwards [hae_ν_unitDisk, hJ_ae k0r] with z hz h2
        rw [h2, ← weightedKernel_eq hφ₀ hz hr, RCLike.inner_apply', Complex.conj_mul',
          Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [MeasureTheory.integral_congr_ae hae_sq, integral_diffMeasure_real hφ₀ hφ₁ hle]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  -- Conclude the perturbation bound
  have hdiff_eq : weightedKernel φ₁ p q - weightedKernel φ₀ p q -
      ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ₀ z ^ 2 - φ₁ z ^ 2) : ℝ) •
        (weightedKernel φ₀ p z * weightedKernel φ₀ z q) =
      inner ℂ (T k0p) (S (T k0q)) := by
    rw [hk1_decomp, hJ_inner_eq]; ring
  rw [hdiff_eq, ← hJ_norm_eq hp, ← hJ_norm_eq hq]
  calc
    ‖inner ℂ (T k0p) (S (T k0q))‖
      ≤ ‖T k0p‖ * ‖S (T k0q)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ (Real.sqrt θ * ‖J k0p‖) * (‖S‖ * ‖T k0q‖) :=
        mul_le_mul (hT_apply_le k0p) (ContinuousLinearMap.le_opNorm S (T k0q))
          (norm_nonneg _) (by positivity)
    _ ≤ (Real.sqrt θ * ‖J k0p‖) * ((1 - θ)⁻¹ * (Real.sqrt θ * ‖J k0q‖)) := by
        gcongr
        exact hT_apply_le k0q
    _ = ((Real.sqrt θ * Real.sqrt θ) / (1 - θ)) * ‖J k0p‖ * ‖J k0q‖ := by ring
    _ = ((1 - c ^ 2) / c ^ 2) * ‖J k0p‖ * ‖J k0q‖ := by
        rw [Real.mul_self_sqrt hθ0, h1θ]

/-! ### Part 2: Geometry of the fiber perturbation `h` (Lemma 3.1) -/

/-- The fiber-radius perturbation `h_{a,e}(z) = max (a * e + (1 - e) * |Im z| - ‖z‖) 0`. -/
noncomputable def hPert (a e : ℝ) (z : ℂ) : ℝ :=
  max (a * e + (1 - e) * |z.im| - ‖z‖) 0

lemma fiberRadius_eq_sub (a e : ℝ) (z : ℂ) :
    fiberRadius a e z = radialWeight z - hPert a e z := by
  unfold fiberRadius radialWeight hPert
  rcases le_total (a * e + (1 - e) * |z.im| - ‖z‖) 0 with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]; ring
  · rw [max_eq_left h, min_eq_right (by linarith)]; ring

lemma hPert_nonneg (a e : ℝ) (z : ℂ) : 0 ≤ hPert a e z := le_max_right _ _

lemma hPert_le_linear' {a e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (z : ℂ) :
    hPert a e z ≤ e * max (a - ‖z‖) 0 := by
  unfold hPert
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h1e : 0 ≤ 1 - e := by linarith
  have h1 : a * e + (1 - e) * |z.im| - ‖z‖ ≤ e * (a - ‖z‖) := by nlinarith
  exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) he0))
    (mul_nonneg he0 (le_max_right _ _))

lemma hPert_eq_zero_of_le_norm {a e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {z : ℂ} (hz : a ≤ ‖z‖) :
    hPert a e z = 0 := by
  have h1 := hPert_le_linear' (a := a) he0 he1 z
  rw [max_eq_right (by linarith), mul_zero] at h1
  exact le_antisymm h1 (hPert_nonneg a e z)

lemma hPert_le_ae_mul_radialWeight {a e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) {z : ℂ} (hz : z ∈ unitDisk) :
    hPert a e z ≤ a * e * radialWeight z := by
  have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
  have h1 := hPert_le_linear' (a := a) he0 he1 z
  have h2 : e * max (a - ‖z‖) 0 ≤ a * e * (1 - ‖z‖) := by
    have h1z : 0 ≤ 1 - ‖z‖ := by linarith
    rcases le_total (a - ‖z‖) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]
      have hdiff : a * e * (1 - ‖z‖) - e * (a - ‖z‖) = e * (1 - a) * ‖z‖ := by ring
      have h1a : 0 ≤ 1 - a := by linarith
      have hnonneg : 0 ≤ e * (1 - a) * ‖z‖ := by positivity
      linarith
  exact h1.trans h2

lemma hPert_le_ae {a e : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1) (z : ℂ) :
    hPert a e z ≤ a * e := by
  have h1 := hPert_le_linear' (a := a) he0 he1 z
  have h2 : max (a - ‖z‖) 0 ≤ a := max_le (by linarith [norm_nonneg z]) ha0
  exact h1.trans (by nlinarith)

lemma fiberRadius_dom {a e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) {z : ℂ} (hz : z ∈ unitDisk) :
    (1 - a * e) * radialWeight z ≤ fiberRadius a e z ∧ fiberRadius a e z ≤ radialWeight z := by
  rw [fiberRadius_eq_sub]
  have h1 := hPert_le_ae_mul_radialWeight ha0 ha1 he0 he1 hz
  have h0 := hPert_nonneg a e z
  exact ⟨by linarith, by linarith⟩

lemma radialWeight_sq_sub_fiberRadius_sq (a e : ℝ) (z : ℂ) :
    radialWeight z ^ 2 - fiberRadius a e z ^ 2 =
      2 * radialWeight z * hPert a e z - hPert a e z ^ 2 := by
  rw [fiberRadius_eq_sub]; ring

/-! ### Part 3: First-variation reduction (Proposition 4.1) -/

/-- Real part of the unperturbed kernel product `F(z) = Re (G(conj z) * G(-z))`. -/
noncomputable def kernelProdRe (z : ℂ) : ℝ :=
  (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)).re

/-- First variation integral `L_e = ∫_𝔻 2 f(z) h_{a,e}(z) F(z) dm(z)`. -/
noncomputable def firstVariationL (a e : ℝ) : ℝ :=
  ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) * kernelProdRe z

/-- Chain rule for `radialKernelG` composed with a `ℂ`-valued curve of a real variable. -/
lemma hasDerivAt_radialKernelG_comp_real {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hne : g t ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ radialKernelG (g s)) (radialKernelG' (g t) * g') t := by
  have h1ne : 1 - g t ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnum : HasDerivAt (fun s : ℝ ↦ (12 : ℂ) * (1 + g s)) (12 * g') t := by
    simpa using ((hasDerivAt_const t (1 : ℂ)).fun_add hg).const_mul (12 : ℂ)
  have hden1 : HasDerivAt (fun s : ℝ ↦ 1 - g s) (-g') t := by
    simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub hg
  have hden : HasDerivAt (fun s : ℝ ↦ (1 - g s) ^ 4) (4 * (1 - g t) ^ 3 * (-g')) t := by
    simpa using hden1.fun_pow 4
  have hquot := hnum.fun_div hden (pow_ne_zero 4 h1ne)
  convert hquot using 1
  · rfl
  · unfold radialKernelG'
    field_simp [h1ne]
    ring

lemma norm_radialKernelG_prod_sub_le {a e : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (he0 : 0 < e) (he1 : e ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖radialKernelG ((1 - e ^ 2 : ℝ) * starRingEnd ℂ z) *
        radialKernelG (-((1 - e ^ 2 : ℝ) * z)) -
      radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)‖ ≤
      2 * a * radialKernelGReal a * radialKernelG'Real a * e ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ radialKernelG ((t : ℂ) * starRingEnd ℂ z) * radialKernelG (-((t : ℂ) * z))
  let g' : ℝ → ℂ := fun t ↦
    radialKernelG' ((t : ℂ) * starRingEnd ℂ z) * starRingEnd ℂ z * radialKernelG (-((t : ℂ) * z)) +
    radialKernelG ((t : ℂ) * starRingEnd ℂ z) * (radialKernelG' (-((t : ℂ) * z)) * (-z))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ⟨ht0, ht1⟩
    have h1_lt : ‖(t : ℂ) * starRingEnd ℂ z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, Complex.norm_conj]
      nlinarith [norm_nonneg z]
    have h2_lt : ‖-((t : ℂ) * z)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg z]
    have h1_ne : (t : ℂ) * starRingEnd ℂ z ≠ 1 := fun h ↦ by rw [h, norm_one] at h1_lt; exact lt_irrefl 1 h1_lt
    have h2_ne : -((t : ℂ) * z) ≠ 1 := fun h ↦ by rw [h, norm_one] at h2_lt; exact lt_irrefl 1 h2_lt
    have hd_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd1_arg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * starRingEnd ℂ z) (starRingEnd ℂ z) t := by
      simpa using hd_ofReal.mul_const (starRingEnd ℂ z)
    have hd2_arg : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * z)) (-z) t := by
      simpa using hd_ofReal.mul_const (-z)
    have hd1 : HasDerivAt (fun s : ℝ ↦ radialKernelG ((s : ℂ) * starRingEnd ℂ z))
        (radialKernelG' ((t : ℂ) * starRingEnd ℂ z) * starRingEnd ℂ z) t :=
      hasDerivAt_radialKernelG_comp_real hd1_arg h1_ne
    have hd2 : HasDerivAt (fun s : ℝ ↦ radialKernelG (-((s : ℂ) * z)))
        (radialKernelG' (-((t : ℂ) * z)) * (-z)) t :=
      hasDerivAt_radialKernelG_comp_real hd2_arg h2_ne
    exact (hd1.mul hd2).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * a * radialKernelGReal a * radialKernelG'Real a := by
    intro t ⟨ht0, ht1⟩
    have h1_le : ‖(t : ℂ) * starRingEnd ℂ z‖ ≤ a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, Complex.norm_conj]
      nlinarith [norm_nonneg z]
    have h2_le : ‖-((t : ℂ) * z)‖ ≤ a := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg z]
    have hG1 := norm_radialKernelG_le ha1 h1_le
    have hG2 := norm_radialKernelG_le ha1 h2_le
    have hG'1 := norm_radialKernelG'_le ha1 h1_le
    have hG'2 := norm_radialKernelG'_le ha1 h2_le
    have hM0_pos : 0 ≤ radialKernelGReal a := (norm_nonneg _).trans hG1
    have hM1_pos : 0 ≤ radialKernelG'Real a := (norm_nonneg _).trans hG'1
    calc
      ‖g' t‖ ≤ ‖radialKernelG' ((t : ℂ) * starRingEnd ℂ z) * starRingEnd ℂ z * radialKernelG (-((t : ℂ) * z))‖ +
          ‖radialKernelG ((t : ℂ) * starRingEnd ℂ z) * (radialKernelG' (-((t : ℂ) * z)) * (-z))‖ :=
          norm_add_le _ _
      _ = ‖radialKernelG' ((t : ℂ) * starRingEnd ℂ z)‖ * ‖z‖ * ‖radialKernelG (-((t : ℂ) * z))‖ +
          ‖radialKernelG ((t : ℂ) * starRingEnd ℂ z)‖ * (‖radialKernelG' (-((t : ℂ) * z))‖ * ‖z‖) := by
          simp only [norm_mul, Complex.norm_conj, norm_neg]
      _ ≤ radialKernelG'Real a * a * radialKernelGReal a +
          radialKernelGReal a * (radialKernelG'Real a * a) := by
          gcongr
      _ = 2 * a * radialKernelGReal a * radialKernelG'Real a := by ring
  have hx_mem : 1 - e ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 1)
    h1_mem hx_mem
  have hnorm_diff : ‖(1 - e ^ 2 : ℝ) - 1‖ = e ^ 2 := by
    rw [Real.norm_eq_abs, show (1 - e ^ 2 : ℝ) - 1 = -(e ^ 2) by ring, abs_neg,
      abs_of_nonneg (sq_nonneg e)]
  rw [hnorm_diff] at hmvt
  simpa [g] using hmvt

private lemma integrableOn_two_fh (a e : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) unitDisk := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z))
      (Metric.closedBall (0 : ℂ) 1) := by
    unfold radialWeight hPert; fun_prop
  exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall

private lemma integrableOn_diff_weight (a e : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2))
      unitDisk := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2))
      (Metric.closedBall (0 : ℂ) 1) := by
    unfold radialWeight fiberRadius
    exact continuousOn_const.mul
      (((continuous_const.sub continuous_norm).pow 2).sub
        (((continuous_const.sub continuous_norm).min
          (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_im)))).pow 2)).continuousOn
  exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall

private lemma integral_two_fh_le {a e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) ≤ a * e / 6 := by
  have hint_f2 : IntegrableOn (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * radialWeight z ^ 2) unitDisk := by
    have hcont : ContinuousOn (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * radialWeight z ^ 2)
        (Metric.closedBall (0 : ℂ) 1) := by
      unfold radialWeight; fun_prop
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hmono : ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) ≤
      ∫ z in unitDisk, (2 * a * e) * ((2 * Real.pi)⁻¹ * radialWeight z ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_two_fh a e) (hint_f2.const_mul _)
      measurableSet_unitDisk ?_
    intro z hz
    have hf0 : 0 ≤ radialWeight z := (isHartogsWeight_radialWeight.pos z hz).le
    have hh := hPert_le_ae_mul_radialWeight ha0 ha1 he0 he1 hz
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    calc (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)
        ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * (a * e * radialWeight z)) := by
          apply mul_le_mul_of_nonneg_left _ hpi
          exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2 * a * e * ((2 * Real.pi)⁻¹ * radialWeight z ^ 2) := by ring
  have hconst : ∫ z in unitDisk, (2 * a * e) * ((2 * Real.pi)⁻¹ * radialWeight z ^ 2) =
      (2 * a * e) * ∫ z in unitDisk, (2 * Real.pi)⁻¹ * radialWeight z ^ 2 :=
    MeasureTheory.integral_const_mul _ _
  rw [hconst, integral_radialWeight_sq] at hmono
  linarith

private lemma integral_diff_weight_le {a e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) ≤ a * e / 6 := by
  have h1 : ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) ≤
      ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_diff_weight a e) (integrableOn_two_fh a e)
      measurableSet_unitDisk ?_
    intro z _
    rw [radialWeight_sq_sub_fiberRadius_sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (hPert a e z)]) (by positivity)
  exact h1.trans (integral_two_fh_le ha0 ha1 he0 he1)

private lemma diff_weight_nonneg {a e : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (he0 : 0 < e) (he1 : e < 1) {z : ℂ} (hz : z ∈ unitDisk) :
    0 ≤ (2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) := by
  have hle : fiberRadius a e z ≤ radialWeight z := (fiberRadius_dom ha0 ha1.le he0.le he1.le hz).2
  have hpos : 0 < fiberRadius a e z := (isHartogsWeight_fiberRadius ha1 he0 he1).pos z hz
  exact mul_nonneg (by positivity) (by nlinarith)

private lemma integral_L2_nu_bound_real {a e r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (he0 : 0 < e) (he1 : e < 1) (hr : |r| < 1) :
    ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
      ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2 ≤ radialKernelGReal a ^ 2 * (a * e / 6) := by
  have hr_mem : (r : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hr
  have hM0_pos : 0 ≤ radialKernelGReal a := by
    unfold radialKernelGReal
    have : 0 < 1 - a := by linarith
    positivity
  have hMr_pos : 0 ≤ radialKernelGReal |r| := by
    unfold radialKernelGReal
    have : 0 < 1 - |r| := by linarith
    positivity
  have hpoint : ∀ z ∈ unitDisk,
      ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
        ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2 ≤
      radialKernelGReal a ^ 2 * ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) := by
    intro z hz
    by_cases hza : ‖z‖ ≤ a
    · have hnorm_le : ‖weightedKernel radialWeight z (r : ℂ)‖ ≤ radialKernelGReal a := by
        rw [weightedKernel_radialWeight hz hr_mem]
        refine norm_radialKernelG_le ha1 ?_
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_nonneg z, abs_nonneg r]
      have hsq_le : ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2 ≤ radialKernelGReal a ^ 2 := by
        nlinarith [norm_nonneg (weightedKernel radialWeight z (r : ℂ))]
      have hw0 := diff_weight_nonneg ha0.le ha1 he0 he1 hz
      calc ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
            ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2
          ≤ ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) * radialKernelGReal a ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hw0
        _ = radialKernelGReal a ^ 2 * ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) := by ring
    · push Not at hza
      have hh0 : hPert a e z = 0 := hPert_eq_zero_of_le_norm he0.le he1.le hza.le
      rw [radialWeight_sq_sub_fiberRadius_sq, hh0]; simp
  have hint_lhs : IntegrableOn (fun z : ℂ ↦
      ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
        ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2) unitDisk := by
    refine ((integrableOn_diff_weight a e).const_mul (radialKernelGReal |r| ^ 2)).mono' ?_ ?_
    · have hK_cont : ContinuousOn (fun z : ℂ ↦ weightedKernel radialWeight z (r : ℂ)) unitDisk := by
        have h1 : ContinuousOn (fun z : ℂ ↦ radialKernelG (z * starRingEnd ℂ (r : ℂ))) unitDisk := by
          intro z hz
          have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
          have hzr_lt : ‖z * starRingEnd ℂ (r : ℂ)‖ < 1 := by
            rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
            nlinarith [norm_nonneg z, abs_nonneg r]
          have hne : z * starRingEnd ℂ (r : ℂ) ≠ 1 := fun h ↦ by
            rw [h, norm_one] at hzr_lt; exact lt_irrefl 1 hzr_lt
          exact ((hasDerivAt_radialKernelG hne).continuousAt.comp
            (f := fun w : ℂ ↦ w * starRingEnd ℂ (r : ℂ))
            ((continuous_id.mul continuous_const).continuousAt)).continuousWithinAt
        exact h1.congr (fun z hz ↦ weightedKernel_radialWeight hz hr_mem)
      exact ((integrableOn_diff_weight a e).aestronglyMeasurable.mul
        ((hK_cont.norm.pow 2).aestronglyMeasurable measurableSet_unitDisk))
    · filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
      have hw0 := diff_weight_nonneg ha0.le ha1 he0 he1 hz
      have hnorm_le : ‖weightedKernel radialWeight z (r : ℂ)‖ ≤ radialKernelGReal |r| := by
        rw [weightedKernel_radialWeight hz hr_mem]
        refine norm_radialKernelG_le hr ?_
        have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_nonneg z, abs_nonneg r]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (sq_nonneg _))]
      have hsq_le : ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2 ≤ radialKernelGReal |r| ^ 2 := by
        nlinarith [norm_nonneg (weightedKernel radialWeight z (r : ℂ))]
      calc ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
            ‖weightedKernel radialWeight z (r : ℂ)‖ ^ 2
          ≤ ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) * radialKernelGReal |r| ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hw0
        _ = radialKernelGReal |r| ^ 2 * ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) := by ring
  have h1 := MeasureTheory.setIntegral_mono_on hint_lhs
    ((integrableOn_diff_weight a e).const_mul (radialKernelGReal a ^ 2)) measurableSet_unitDisk hpoint
  rw [MeasureTheory.integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_diff_weight_le ha0.le ha1.le he0.le he1.le) (sq_nonneg _))

private lemma perturbation_first_order_diff_bound {a e : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (he0 : 0 < e) (he1 : e ≤ 1 / 4) :
    let x : ℝ := 1 - e ^ 2
    ‖(∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) : ℝ) •
        (weightedKernel radialWeight (x : ℂ) z * weightedKernel radialWeight z ((-x : ℝ) : ℂ))) -
      (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
        (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)))‖ ≤
      (1 / 2) * a ^ 2 * radialKernelGReal a ^ 2 * e ^ 2 +
        (1 / 12) * a ^ 2 * radialKernelGReal a * radialKernelG'Real a * e ^ 2 ∧
    (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
        (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z))).re = firstVariationL a e := by
  intro x
  have hx0 : 0 < x := by simp only [x]; nlinarith
  have hx1 : x < 1 := by simp only [x]; nlinarith
  have hxp : (x : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hxq : ((-x : ℝ) : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx0]
    exact hx1
  have he_lt1 : e < 1 := by linarith
  have hφ₀ := isHartogsWeight_radialWeight
  let M₀ : ℝ := radialKernelGReal a
  let M₁ : ℝ := radialKernelG'Real a
  have hM₀_pos : 0 < M₀ := by
    unfold M₀ radialKernelGReal
    have : 0 < 1 - a := by linarith
    positivity
  have hM₁_pos : 0 < M₁ := by
    unfold M₁ radialKernelG'Real
    have : 0 < 1 - a := by linarith
    positivity
  have hint_2fh := integrableOn_two_fh a e
  have h2fh_bound := integral_two_fh_le ha0.le ha1.le he0.le he_lt1.le
  have hVx_eq :
      (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) : ℝ) •
        (weightedKernel radialWeight (x : ℂ) z * weightedKernel radialWeight z ((-x : ℝ) : ℂ))) =
      ∫ z in unitDisk,
        ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) : ℝ) •
          (radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_unitDisk (fun z hz ↦ ?_)
    rw [radialWeight_sq_sub_fiberRadius_sq, weightedKernel_radialWeight hxp hz,
      weightedKernel_radialWeight hz hxq]
    congr 2; simp [mul_comm]
  have hint_Vx : IntegrableOn (fun z : ℂ ↦
      ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) : ℝ) •
        (radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z)))) unitDisk := by
    refine (hint_2fh.const_mul (M₀ ^ 2)).mono' ?_ ?_
    · have hG_cont : ContinuousOn (fun z : ℂ ↦
          radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z))) unitDisk := by
        intro z hz
        have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
        have h1_ne : (x : ℂ) * starRingEnd ℂ z ≠ 1 := by
          intro h
          have : ‖(x : ℂ) * starRingEnd ℂ z‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, Complex.norm_conj]
            nlinarith [norm_nonneg z]
          rw [h, norm_one] at this; exact lt_irrefl 1 this
        have h2_ne : -((x : ℂ) * z) ≠ 1 := by
          intro h
          have : ‖-((x : ℂ) * z)‖ < 1 := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
            nlinarith [norm_nonneg z]
          rw [h, norm_one] at this; exact lt_irrefl 1 this
        exact (((hasDerivAt_radialKernelG h1_ne).continuousAt.comp
          (f := fun w : ℂ ↦ (x : ℂ) * starRingEnd ℂ w)
          (continuous_const.mul Complex.continuous_conj).continuousAt).mul
          ((hasDerivAt_radialKernelG h2_ne).continuousAt.comp
            (f := fun w : ℂ ↦ -((x : ℂ) * w))
            (continuous_const.mul continuous_id).neg.continuousAt)).continuousWithinAt
      have hw_cont : ContinuousOn (fun z : ℂ ↦
          (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2)) unitDisk := by
        unfold radialWeight hPert; fun_prop
      exact (hw_cont.smul hG_cont).aestronglyMeasurable measurableSet_unitDisk
    · filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
      by_cases hza : ‖z‖ ≤ a
      · have hw_nonneg : 0 ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) := by
          rw [← radialWeight_sq_sub_fiberRadius_sq]
          exact diff_weight_nonneg ha0.le ha1 he0 he_lt1 hz
        have hG1 : ‖radialKernelG ((x : ℂ) * starRingEnd ℂ z)‖ ≤ M₀ := by
          refine norm_radialKernelG_le ha1 ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, Complex.norm_conj]
          nlinarith [norm_nonneg z]
        have hG2 : ‖radialKernelG (-((x : ℂ) * z))‖ ≤ M₀ := by
          refine norm_radialKernelG_le ha1 ?_
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
          nlinarith [norm_nonneg z]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nonneg, norm_mul]
        have h1 : ‖radialKernelG ((x : ℂ) * starRingEnd ℂ z)‖ * ‖radialKernelG (-((x : ℂ) * z))‖ ≤ M₀ ^ 2 := by
          nlinarith [norm_nonneg (radialKernelG ((x : ℂ) * starRingEnd ℂ z)),
            norm_nonneg (radialKernelG (-((x : ℂ) * z)))]
        have hpi0 : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) Real.pi_pos.le)
        have hw_le : (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) ≤
            (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hpi0
        have hw2_nonneg : 0 ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) :=
          mul_nonneg hpi0 (mul_nonneg (mul_nonneg (by norm_num) (hφ₀.pos z hz).le) (hPert_nonneg a e z))
        calc
          (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) *
              (‖radialKernelG ((x : ℂ) * starRingEnd ℂ z)‖ * ‖radialKernelG (-((x : ℂ) * z))‖)
            ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) * M₀ ^ 2 :=
              mul_le_mul hw_le h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw2_nonneg
          _ = M₀ ^ 2 * ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) := by ring
      · push Not at hza
        have hh0 : hPert a e z = 0 := hPert_eq_zero_of_le_norm he0.le he_lt1.le hza.le
        simp [hh0]
  have hint_V1 : IntegrableOn (fun z : ℂ ↦
      ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
        (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z))) unitDisk := by
    refine (hint_2fh.const_mul (M₀ ^ 2)).mono' ?_ ?_
    · have hG_cont : ContinuousOn (fun z : ℂ ↦
          radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)) unitDisk := by
        intro z hz
        have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
        have h1_ne : starRingEnd ℂ z ≠ 1 := fun h ↦ by
          have : ‖starRingEnd ℂ z‖ < 1 := by simpa using hz_lt
          rw [h, norm_one] at this; exact lt_irrefl 1 this
        have h2_ne : -z ≠ 1 := fun h ↦ by
          have : ‖-z‖ < 1 := by simpa using hz_lt
          rw [h, norm_one] at this; exact lt_irrefl 1 this
        exact (((hasDerivAt_radialKernelG h1_ne).continuousAt.comp
          (f := fun w : ℂ ↦ starRingEnd ℂ w) Complex.continuous_conj.continuousAt).mul
          ((hasDerivAt_radialKernelG h2_ne).continuousAt.comp
            (f := fun w : ℂ ↦ -w) continuous_neg.continuousAt)).continuousWithinAt
      have hw_cont : ContinuousOn (fun z : ℂ ↦
          (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) unitDisk := by
        unfold radialWeight hPert; fun_prop
      exact (hw_cont.smul hG_cont).aestronglyMeasurable measurableSet_unitDisk
    · filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
      by_cases hza : ‖z‖ ≤ a
      · have hw_nonneg : 0 ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) := by
          have := (hφ₀.pos z hz).le; have := hPert_nonneg a e z
          positivity
        have hG1 : ‖radialKernelG (starRingEnd ℂ z)‖ ≤ M₀ :=
          norm_radialKernelG_le ha1 (by simpa using hza)
        have hG2 : ‖radialKernelG (-z)‖ ≤ M₀ :=
          norm_radialKernelG_le ha1 (by simpa using hza)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nonneg, norm_mul]
        have h1 : ‖radialKernelG (starRingEnd ℂ z)‖ * ‖radialKernelG (-z)‖ ≤ M₀ ^ 2 := by
          nlinarith [norm_nonneg (radialKernelG (starRingEnd ℂ z)), norm_nonneg (radialKernelG (-z))]
        calc
          (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) *
              (‖radialKernelG (starRingEnd ℂ z)‖ * ‖radialKernelG (-z)‖)
            ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) * M₀ ^ 2 :=
              mul_le_mul_of_nonneg_left h1 hw_nonneg
          _ = M₀ ^ 2 * ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) := by ring
      · push Not at hza
        have hh0 : hPert a e z = 0 := hPert_eq_zero_of_le_norm he0.le he_lt1.le hza.le
        simp [hh0]
  refine ⟨?_, ?_⟩
  · rw [hVx_eq, ← MeasureTheory.integral_sub hint_Vx hint_V1]
    have hdom_int : IntegrableOn (fun z : ℂ ↦
        (M₀ ^ 2 * (a * e) ^ 2) * (2 * Real.pi)⁻¹ +
        (2 * a * M₀ * M₁ * e ^ 2) * ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z))) unitDisk :=
      (integrableOn_const measure_ball_lt_top.ne).add (hint_2fh.const_mul _)
    have hnorm_le :
        ‖∫ z in unitDisk,
          (((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) : ℝ) •
            (radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z))) -
          ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
            (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)))‖ ≤
        ∫ z in unitDisk,
          ((M₀ ^ 2 * (a * e) ^ 2) * (2 * Real.pi)⁻¹ +
           (2 * a * M₀ * M₁ * e ^ 2) * ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z))) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on (hint_Vx.sub hint_V1).norm hdom_int
        measurableSet_unitDisk ?_
      intro z hz
      by_cases hza : ‖z‖ ≤ a
      · have hsplit :
            ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z - hPert a e z ^ 2) : ℝ) •
              (radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z))) -
            ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
              (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)) =
            (-((2 * Real.pi)⁻¹ * hPert a e z ^ 2) : ℝ) •
              (radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z))) +
            ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
              (radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z)) -
                radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hpi0 : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) Real.pi_pos.le)
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hpi0 (sq_nonneg _)), norm_mul]
          have hG1 : ‖radialKernelG ((x : ℂ) * starRingEnd ℂ z)‖ ≤ M₀ := by
            refine norm_radialKernelG_le ha1 ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, Complex.norm_conj]
            nlinarith [norm_nonneg z]
          have hG2 : ‖radialKernelG (-((x : ℂ) * z))‖ ≤ M₀ := by
            refine norm_radialKernelG_le ha1 ?_
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
            nlinarith [norm_nonneg z]
          have hh_le : hPert a e z ^ 2 ≤ (a * e) ^ 2 := by
            have := hPert_le_ae ha0.le he0.le he_lt1.le z
            nlinarith [hPert_nonneg a e z]
          have hGprod : ‖radialKernelG ((x : ℂ) * starRingEnd ℂ z)‖ *
              ‖radialKernelG (-((x : ℂ) * z))‖ ≤ M₀ ^ 2 := by
            nlinarith [norm_nonneg (radialKernelG ((x : ℂ) * starRingEnd ℂ z)),
              norm_nonneg (radialKernelG (-((x : ℂ) * z)))]
          calc
            (2 * Real.pi)⁻¹ * hPert a e z ^ 2 *
                (‖radialKernelG ((x : ℂ) * starRingEnd ℂ z)‖ * ‖radialKernelG (-((x : ℂ) * z))‖)
              ≤ (2 * Real.pi)⁻¹ * (a * e) ^ 2 * M₀ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hh_le hpi0) hGprod
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hpi0 (sq_nonneg _))
            _ = M₀ ^ 2 * (a * e) ^ 2 * (2 * Real.pi)⁻¹ := by ring
        · have hw0 : 0 ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) := by
            have := (hφ₀.pos z hz).le; have := hPert_nonneg a e z
            positivity
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
          have hmvt := norm_radialKernelG_prod_sub_le ha0 ha1 he0 he1 hza
          calc
            (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) *
                ‖radialKernelG ((x : ℂ) * starRingEnd ℂ z) * radialKernelG (-((x : ℂ) * z)) -
                  radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)‖
              ≤ (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) * (2 * a * M₀ * M₁ * e ^ 2) :=
                mul_le_mul_of_nonneg_left hmvt hw0
            _ = 2 * a * M₀ * M₁ * e ^ 2 * ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) := by ring
      · push Not at hza
        have hh0 : hPert a e z = 0 := hPert_eq_zero_of_le_norm he0.le he_lt1.le hza.le
        simp only [hh0, mul_zero, sq, sub_self, zero_smul, norm_zero, add_zero]
        positivity
    have hvol_disk : ∫ _ in unitDisk, (M₀ ^ 2 * (a * e) ^ 2) * (2 * Real.pi)⁻¹ =
        (1 / 2) * a ^ 2 * M₀ ^ 2 * e ^ 2 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, unitDisk,
        Complex.volume_ball]
      have hto : (ENNReal.ofReal (1 : ℝ) ^ 2 * (NNReal.pi : ℝ≥0∞)).toReal = Real.pi := by simp
      rw [hto]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne]
    refine hnorm_le.trans ?_
    have hint_const : IntegrableOn (fun _ : ℂ ↦ (M₀ ^ 2 * (a * e) ^ 2) * (2 * Real.pi)⁻¹) unitDisk :=
      integrableOn_const (by rw [unitDisk]; exact measure_ball_lt_top.ne)
    rw [MeasureTheory.integral_add hint_const (hint_2fh.const_mul _),
      hvol_disk, MeasureTheory.integral_const_mul]
    have hstep1 : 2 * a * M₀ * M₁ * e ^ 2 *
        ∫ z in unitDisk, (2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) ≤
        2 * a * M₀ * M₁ * e ^ 2 * (a * e / 6) :=
      mul_le_mul_of_nonneg_left h2fh_bound (by positivity)
    have hstep2 : 2 * a * M₀ * M₁ * e ^ 2 * (a * e / 6) ≤ (1 / 12) * a ^ 2 * M₀ * M₁ * e ^ 2 := by
      have : (2 * a * M₀ * M₁ * e ^ 2) * (a * e / 6) = (1 / 3) * a ^ 2 * M₀ * M₁ * e ^ 2 * e := by ring
      rw [this]
      have hpos : 0 ≤ a ^ 2 * M₀ * M₁ * e ^ 2 := by positivity
      nlinarith
    linarith
  · have h1 := (Complex.reCLM.integral_comp_comm hint_V1).symm
    rw [← Complex.reCLM_apply, h1]
    unfold firstVariationL kernelProdRe
    refine MeasureTheory.setIntegral_congr_fun measurableSet_unitDisk (fun z _ ↦ ?_)
    simp [Complex.real_smul]

/-- **Proposition 4.1 (Reduction to the first variation)**:
for `0 < a < 1`, `0 < e ≤ 1/4`, and `x_e = 1 - e^2`,
`|(k_e(x_e, -x_e)).re - L_e| ≤ (24 + (7/6) a² M₀² + (1/12) a² M₀ M₁) * e²`. -/
theorem perturbation_reduction_bound {a e : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (he0 : 0 < e) (he1 : e ≤ 1 / 4) :
    |(weightedKernel (fiberRadius a e) ((1 - e ^ 2 : ℝ) : ℂ) ((-(1 - e ^ 2 : ℝ) : ℂ))).re -
      firstVariationL a e| ≤
      (24 + (7 / 6) * a ^ 2 * radialKernelGReal a ^ 2 +
        (1 / 12) * a ^ 2 * radialKernelGReal a * radialKernelG'Real a) * e ^ 2 := by
  let x : ℝ := 1 - e ^ 2
  have hx0 : 0 < x := by simp only [x]; nlinarith
  have hx1 : x < 1 := by simp only [x]; nlinarith
  have hxp : (x : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0]
    exact hx1
  have hxq : ((-x : ℝ) : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hx0]
    exact hx1
  have he_lt1 : e < 1 := by linarith
  have hφ₀ := isHartogsWeight_radialWeight
  have hφ₁ := isHartogsWeight_fiberRadius ha1 he0 he_lt1
  let c : ℝ := 1 - a * e
  have hc0 : 0 < c := by simp only [c]; nlinarith
  have hc1 : c ≤ 1 := by simp only [c]; nlinarith
  have hdom : ∀ z ∈ unitDisk, c * radialWeight z ≤ fiberRadius a e z ∧
      fiberRadius a e z ≤ radialWeight z :=
    fun z hz ↦ fiberRadius_dom ha0.le ha1.le he0.le he_lt1.le hz
  let M₀ : ℝ := radialKernelGReal a
  let M₁ : ℝ := radialKernelG'Real a
  have hM₀_pos : 0 < M₀ := by
    unfold M₀ radialKernelGReal
    have : 0 < 1 - a := by linarith
    positivity
  -- Apply Lemma 2.4
  have hpert := weightedKernel_perturbation hφ₀ hφ₁ hc0 hc1 hdom hxp hxq
  -- Bound (i): ‖k₀(x, -x)‖ = ‖G(-x²)‖ ≤ 24 e²
  have hk0_eq : weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ) = radialKernelG ((-(x ^ 2) : ℝ) : ℂ) := by
    rw [weightedKernel_radialWeight hxp hxq]
    congr 1; simp [sq]
  have hbound_i : ‖weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ)‖ ≤ 24 * e ^ 2 := by
    rw [hk0_eq, radialKernelG_ofReal, Complex.norm_real, Real.norm_eq_abs]
    unfold radialKernelGReal
    have hnum_pos : 0 ≤ 12 * (1 + -(x ^ 2)) := by nlinarith
    have hden_ge : (1 : ℝ) ≤ (1 - -(x ^ 2)) ^ 4 := by
      have h1 : 1 ≤ 1 - -(x ^ 2) := by nlinarith
      exact one_le_pow₀ h1
    rw [abs_of_nonneg (div_nonneg hnum_pos (by positivity))]
    calc
      12 * (1 + -(x ^ 2)) / (1 - -(x ^ 2)) ^ 4
        ≤ 12 * (1 - x ^ 2) / 1 := div_le_div₀ (by nlinarith) (by linarith) zero_lt_one hden_ge
      _ = 12 * e ^ 2 * (2 - e ^ 2) := by simp only [x]; ring
      _ ≤ 24 * e ^ 2 := by nlinarith [sq_nonneg e]
  -- Bound (ii): perturbation remainder ≤ (2/3) a² M₀² e²
  have hratio_le : (1 - c ^ 2) / c ^ 2 ≤ 4 * a * e := by
    have hae_le : a * e ≤ 1 / 4 := by nlinarith
    have hc_ge : 3 / 4 ≤ c := by simp only [c]; linarith
    have hc2_ge : 1 / 2 ≤ c ^ 2 := by nlinarith
    have hnum_le : 1 - c ^ 2 ≤ 2 * a * e := by simp only [c]; nlinarith
    calc (1 - c ^ 2) / c ^ 2 ≤ (2 * a * e) / (1 / 2) :=
          div_le_div₀ (by nlinarith) hnum_le (by norm_num) hc2_ge
      _ = 4 * a * e := by ring
  have hbound_ii :
      ‖weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) -
        weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ) -
        ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) : ℝ) •
          (weightedKernel radialWeight (x : ℂ) z *
            weightedKernel radialWeight z ((-x : ℝ) : ℂ))‖ ≤
        (2 / 3) * a ^ 2 * M₀ ^ 2 * e ^ 2 := by
    have hsqrt1 : Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
        ‖weightedKernel radialWeight z (x : ℂ)‖ ^ 2) ≤ Real.sqrt (M₀ ^ 2 * (a * e / 6)) :=
      Real.sqrt_le_sqrt (integral_L2_nu_bound_real ha0 ha1 he0 he_lt1 (by rwa [abs_of_pos hx0]))
    have hsqrt2 : Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
        ‖weightedKernel radialWeight z ((-x : ℝ) : ℂ)‖ ^ 2) ≤ Real.sqrt (M₀ ^ 2 * (a * e / 6)) :=
      Real.sqrt_le_sqrt (integral_L2_nu_bound_real ha0 ha1 he0 he_lt1 (by rwa [abs_neg, abs_of_pos hx0]))
    calc
      _ ≤ ((1 - c ^ 2) / c ^ 2) *
            Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
              ‖weightedKernel radialWeight z (x : ℂ)‖ ^ 2) *
            Real.sqrt (∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2)) *
              ‖weightedKernel radialWeight z ((-x : ℝ) : ℂ)‖ ^ 2) := hpert
      _ ≤ (4 * a * e) * Real.sqrt (M₀ ^ 2 * (a * e / 6)) * Real.sqrt (M₀ ^ 2 * (a * e / 6)) := by
          gcongr
      _ = (4 * a * e) * (Real.sqrt (M₀ ^ 2 * (a * e / 6)) * Real.sqrt (M₀ ^ 2 * (a * e / 6))) := by ring
      _ = (4 * a * e) * (M₀ ^ 2 * (a * e / 6)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = (2 / 3) * a ^ 2 * M₀ ^ 2 * e ^ 2 := by ring
  -- Bounds (iii) + (iv) and identification of V_1.re
  let V_x : ℂ := ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (radialWeight z ^ 2 - fiberRadius a e z ^ 2) : ℝ) •
    (weightedKernel radialWeight (x : ℂ) z * weightedKernel radialWeight z ((-x : ℝ) : ℂ))
  let V_1 : ℂ := ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z) : ℝ) •
    (radialKernelG (starRingEnd ℂ z) * radialKernelG (-z))
  obtain ⟨hbound_iii_iv, hV1_re⟩ := perturbation_first_order_diff_bound ha0 ha1 he0 he1
  -- Combine via triangle inequality
  have hre_le : |(weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ)).re - firstVariationL a e| ≤
      ‖weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) - V_1‖ := by
    rw [← hV1_re, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have htri : ‖weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) - V_1‖ ≤
      ‖weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) -
        weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ) - V_x‖ +
      ‖weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ)‖ +
      ‖V_x - V_1‖ := by
    have heq : weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) - V_1 =
        (weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) -
          weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ) - V_x) +
        weightedKernel radialWeight (x : ℂ) ((-x : ℝ) : ℂ) + (V_x - V_1) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hneg : ((-x : ℝ) : ℂ) = -((1 - e ^ 2 : ℝ) : ℂ) := by simp [x]
  rw [← hneg]
  calc
    |(weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ)).re - firstVariationL a e|
      ≤ ‖weightedKernel (fiberRadius a e) (x : ℂ) ((-x : ℝ) : ℂ) - V_1‖ := hre_le
    _ ≤ (2 / 3) * a ^ 2 * M₀ ^ 2 * e ^ 2 + 24 * e ^ 2 +
          ((1 / 2) * a ^ 2 * M₀ ^ 2 * e ^ 2 + (1 / 12) * a ^ 2 * M₀ * M₁ * e ^ 2) := by
        linarith [htri, hbound_i, hbound_ii, hbound_iii_iv]
    _ = (24 + (7 / 6) * a ^ 2 * M₀ ^ 2 + (1 / 12) * a ^ 2 * M₀ * M₁) * e ^ 2 := by ring

/-- Specialized Proposition 4.1 for `a = 3/4`:
`|(k_e(1 - e², -(1 - e²))).re - L_e| ≤ 41416728 * e² < 2^26 * e²`. -/
theorem perturbation_reduction_three_quarters {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 4) :
    |(weightedKernel (fiberRadius (3 / 4) e) ((1 - e ^ 2 : ℝ) : ℂ) ((-(1 - e ^ 2 : ℝ) : ℂ))).re -
      firstVariationL (3 / 4) e| ≤ 41416728 * e ^ 2 := by
  have h := perturbation_reduction_bound (a := 3 / 4) (by norm_num) (by norm_num) he0 he1
  rw [radialKernelGReal_three_quarters, radialKernelG'Real_three_quarters] at h
  calc
    _ ≤ (24 + 7 / 6 * (3 / 4) ^ 2 * 5376 ^ 2 + 1 / 12 * (3 / 4) ^ 2 * 5376 * 89088) * e ^ 2 := h
    _ = 41416728 * e ^ 2 := by norm_num

end TruthMines.LuQiKengBergmanZeros
