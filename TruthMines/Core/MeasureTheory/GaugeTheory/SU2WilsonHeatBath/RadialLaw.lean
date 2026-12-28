module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.SingleLink
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Creutz's axial sampling law on the actual SU(2) group

Bazavov and Berg, hep-lat/0503006, equations (3)–(7).
The normalized density in the axial coordinate is the semicircular Haar
density tilted by the true staple coefficient.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Filter SU2WilsonBessel
open scoped BigOperators Matrix

/-- The axial marginal of SU(2) Haar, in the half-trace coordinate rather than
the conjugacy angle. The change of variables works through both endpoints. -/
theorem integral_halfTrace_sunHaar_axial (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ g : SUN 2, f (halfTrace g) ∂(sunHaar 2)) =
      (2 / Real.pi) * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * f u := by
  rw [integral_halfTrace_sunHaar f hf]
  let H : ℝ → ℝ := fun u => Real.sqrt (1 - u ^ 2) * f u
  have hH : Continuous H :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).mul hf
  have hc := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun t => -Real.sin t) (g := H)
    (fun t _ => Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn hH
  have hleft : (∫ t in (0 : ℝ)..Real.pi, (H ∘ Real.cos) t * -Real.sin t) =
      -(∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2 * f (Real.cos t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 Real.pi := by
      simpa [uIcc_of_le Real.pi_pos.le] using ht
    have hsin := Real.sin_nonneg_of_mem_Icc ht'
    dsimp only [H, Function.comp_apply]
    rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by nlinarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_sq hsin]
    ring
  rw [hleft, Real.cos_zero, Real.cos_pi] at hc
  have hr : (∫ u in (1 : ℝ)..(-1), H u) = -(∫ u in (-1 : ℝ)..1, H u) :=
    intervalIntegral.integral_symm (-1 : ℝ) 1
  rw [hr] at hc
  rw [neg_inj.mp hc]

theorem stapleNormalizer_su2_one (K : ℝ) :
    stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ∫ g : SUN 2, Real.exp (K * halfTrace g) ∂(sunHaar 2) := by
  unfold stapleNormalizer stapleWeight halfTrace
  simp

/-- The zero-order coefficient already in the Wilson character expansion is
the same axial normalizer, with its constant Wilson-action factor removed. -/
theorem stapleNormalizer_su2_besselDifference (K : ℝ) :
    stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      modifiedBesselI 0 K - modifiedBesselI 2 K := by
  have hc := wilsonCharacterCoeff_eq_besselDifference 0 K
  have hcoeff : wilsonCharacterCoeff 0 K =
      Real.exp (-K) * stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [stapleNormalizer_su2_one, ← integral_const_mul]
    unfold wilsonCharacterCoeff wilsonPlaquetteKernel
    simp only [spinCharacter_zero, mul_one]
    apply integral_congr_ae
    filter_upwards [] with g
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hcoeff] at hc
  exact mul_left_cancel₀ (Real.exp_pos (-K)).ne' hc

theorem stapleNormalizer_su2_bessel (K : ℝ) (hK : K ≠ 0) :
    stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      2 * modifiedBesselI 1 K / K := by
  rw [stapleNormalizer_su2_besselDifference, eq_div_iff hK]
  have h := modifiedBesselI_three_term 0 K
  norm_num at h
  linarith

@[simp] theorem stapleNormalizer_su2_zero :
    stapleNormalizer 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [stapleNormalizer_su2_one]
  simp [Measure.real, measure_univ]

/-- Rotating the vMF centre leaves its normalizer equal to the same Bessel
normalizer, even for negative concentration and for a zero staple. -/
theorem su2_vmf_normalizer (K : ℝ) (V : SUN 2) :
    (∫ g : SUN 2, Real.exp (K * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) =
      stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [stapleNormalizer_su2_one]
  exact integral_mul_right_eq_self (fun g : SUN 2 => Real.exp (K * halfTrace g)) V⁻¹

/-- Every continuous axial test under the tilted law has the exact one-dimensional
integral in the Creutz sampling coordinate. The denominator is the actual Haar
normalizer rather than a proxy radial partition function. -/
theorem su2_vmf_axial_integral (K : ℝ) (V : SUN 2) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ g : SUN 2, f (halfTrace (g * V⁻¹)) * Real.exp (K * halfTrace (g * V⁻¹))
      ∂(sunHaar 2)) / (∫ g : SUN 2, Real.exp (K * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) =
      ((2 / Real.pi) * ∫ u in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * (f u * Real.exp (K * u))) /
          stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2_vmf_normalizer K V]
  have hn := integral_mul_right_eq_self (μ := sunHaar 2) (fun g : SUN 2 =>
    f (halfTrace g) * Real.exp (K * halfTrace g)) V⁻¹
  rw [hn]
  exact congrArg (· / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (integral_halfTrace_sunHaar_axial (fun u => f u * Real.exp (K * u))
      (hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

/-- The normalized axial measure on [-1,1] in the Creutz sampler. -/
noncomputable def creutzAxialMeasure (K : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal
    ((2 / Real.pi) * Real.sqrt (1 - u ^ 2) * Real.exp (K * u) /
      stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ)))

/-- The axial pushforward of the actual tilted Haar probability law is the
Lebesgue density of Creutz's sampling coordinate on the full interval [-1,1]. -/
theorem su2_vmf_axial_measure (K : ℝ) (V : SUN 2) :
    let Z := stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ)
    Measure.map (fun g : SUN 2 => halfTrace (g * V⁻¹))
      ((sunHaar 2).withDensity (fun g => ENNReal.ofReal
        (Real.exp (K * halfTrace (g * V⁻¹)) / Z))) =
      creutzAxialMeasure K := by
  intro Z
  unfold creutzAxialMeasure
  let ψ : SUN 2 → ℝ := fun g => halfTrace (g * V⁻¹)
  let d : SUN 2 → ℝ := fun g => Real.exp (K * ψ g) / Z
  let r : ℝ → ℝ := fun u => (2 / Real.pi) * Real.sqrt (1 - u ^ 2) * Real.exp (K * u) / Z
  have hZ : 0 < Z := stapleNormalizer_pos _ _
  have hψ : Continuous ψ := continuous_halfTrace.comp (continuous_mul_const V⁻¹)
  have hd : Continuous d := (Real.continuous_exp.comp (continuous_const.mul hψ)).div_const Z
  have hr : Continuous r := by
    dsimp only [r]
    fun_prop
  have hd_nn (g : SUN 2) : 0 ≤ d g := div_nonneg (Real.exp_pos _).le hZ.le
  have hr_nn (u : ℝ) : 0 ≤ r u := by dsimp only [r]; positivity
  have hid : Integrable d (sunHaar 2) :=
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hir : Integrable r (volume.restrict (Icc (-1 : ℝ) 1)) := hr.integrableOn_Icc
  let μ := (sunHaar 2).withDensity (fun g => ENNReal.ofReal (d g))
  let ν := (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (r u))
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hid.hasFiniteIntegral
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hir.hasFiniteIntegral
  let _ := μ.isFiniteMeasure_map ψ
  change Measure.map ψ μ = ν
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let φ : ℝ → ℝ := fun u => f u
  have hf : Continuous φ := f.continuous
  change (∫ u, φ u ∂Measure.map ψ μ) = ∫ u, φ u ∂ν
  rw [integral_map hψ.measurable.aemeasurable hf.aestronglyMeasurable]
  have hdm : AEMeasurable (fun g => ENNReal.ofReal (d g)) (sunHaar 2) :=
    (ENNReal.continuous_ofReal.comp hd).aemeasurable
  have hrm : AEMeasurable (fun u => ENNReal.ofReal (r u))
      (volume.restrict (Icc (-1 : ℝ) 1)) := (ENNReal.continuous_ofReal.comp hr).aemeasurable
  dsimp only [μ, ν]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hrm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hd_nn _), ENNReal.toReal_ofReal (hr_nn _), smul_eq_mul]
  have hl : (fun g => d g * φ (ψ g)) =
      fun g => Z⁻¹ * (φ (ψ g) * Real.exp (K * ψ g)) := by
    funext g
    dsimp only [d]
    ring
  have hright : (fun u => r u * φ u) =
      fun u => ((2 / Real.pi) / Z) * (Real.sqrt (1 - u ^ 2) * (φ u * Real.exp (K * u))) := by
    funext u
    dsimp only [r]
    ring
  rw [hl, hright, integral_const_mul, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have he := su2_vmf_axial_integral K V φ hf
  rw [su2_vmf_normalizer K V] at he
  dsimp only [ψ]
  change (∫ g : SUN 2, φ (halfTrace (g * V⁻¹)) * Real.exp (K * halfTrace (g * V⁻¹))
    ∂(sunHaar 2)) / Z =
      ((2 / Real.pi) * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * (φ u * Real.exp (K * u))) / Z at he
  rw [div_eq_mul_inv, mul_comm _ Z⁻¹] at he
  calc
    _ = _ := he
    _ = _ := by ring

/-- The explicit axial density is a probability measure at every real
concentration, including zero and negative concentrations. -/
instance isProbabilityMeasure_creutzAxial (K : ℝ) :
    IsProbabilityMeasure (creutzAxialMeasure K) := by
  have h := su2_vmf_axial_measure K (1 : SUN 2)
  simp only [inv_one, mul_one] at h
  rw [← h]
  constructor
  rw [Measure.map_apply continuous_halfTrace.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let Z := stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hZ : 0 < Z := stapleNormalizer_pos _ _
  have hc : Continuous (fun g : SUN 2 => Real.exp (K * halfTrace g) / Z) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_halfTrace)).div_const _
  have hi : Integrable (fun g : SUN 2 => Real.exp (K * halfTrace g) / Z) (sunHaar 2) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun g => div_nonneg (Real.exp_pos _).le hZ.le),
    integral_div, ← stapleNormalizer_su2_one]
  change ENNReal.ofReal (Z / Z) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Creutz's axial coordinate law on the actual Wilson single-link block
measure. The scale and rotation are the canonical functions of the exterior. -/
theorem su2_singleton_blockHeatBathMeasure_axial {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    let K := β * su2StapleScale U e
    Measure.map (fun X : GaugeConfig 2 L => halfTrace (X e * su2StapleDirection U e))
      (blockHeatBathMeasure 2 β {e} U) =
      creutzAxialMeasure K := by
  intro K
  have he : Measurable (fun X : GaugeConfig 2 L => X e) := measurable_pi_apply e
  have hφ : Measurable (fun g : SUN 2 => halfTrace (g * su2StapleDirection U e)) :=
    (continuous_halfTrace.comp (continuous_mul_const _)).measurable
  calc
    _ = Measure.map (fun g : SUN 2 => halfTrace (g * su2StapleDirection U e))
        (Measure.map (fun X : GaugeConfig 2 L => X e)
          (blockHeatBathMeasure 2 β {e} U)) := (Measure.map_map hφ he).symm
    _ = _ := by
      rw [su2_singleton_blockHeatBathMeasure_eq_vmf hge2]
      have hZ := su2_vmf_normalizer K (su2StapleDirection U e)⁻¹
      simp only [inv_inv] at hZ
      rw [hZ]
      simpa only [inv_inv] using su2_vmf_axial_measure K (su2StapleDirection U e)⁻¹

end TruthMines.Core.MeasureTheory.GaugeTheory
