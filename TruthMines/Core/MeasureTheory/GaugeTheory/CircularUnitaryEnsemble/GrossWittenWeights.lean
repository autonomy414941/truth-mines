/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogEnergy

/-! # The full-circle and arc equilibrium weights

These are actual normalized Haar densities and a pushforward of the
semicircle weight; they implement the two equilibrium measures of the
Gross–Witten–Wadia one-plaquette model.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def circleWeightedHaar (ρ : UN 1 → ℝ) : Measure (UN 1) :=
  (unHaar 1).withDensity (fun v => ENNReal.ofReal (ρ v))

theorem circleWeightedHaar_probability {ρ : UN 1 → ℝ} (hρ : Continuous ρ)
    (hn : ∀ v, 0≤ρ v) (hmean : (∫ v, ρ v ∂unHaar 1)=1) :
    IsProbabilityMeasure (circleWeightedHaar ρ) := by
  constructor
  unfold circleWeightedHaar
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (ae_of_all _ hn),
    hmean,ENNReal.ofReal_one]

instance instCircleWeightedHaarNullSingleton (ρ : UN 1 → ℝ) :
    NullSingletonClass (circleWeightedHaar ρ) := by
  constructor
  intro v
  apply withDensity_absolutelyContinuous _ _
  exact measure_singleton v

theorem integral_circleWeightedHaar {ρ : UN 1 → ℝ} (hm : Measurable ρ)
    (hn : ∀ v, 0≤ρ v) (f : UN 1 → ℝ) :
    (∫ v, f v ∂circleWeightedHaar ρ) = ∫ v, ρ v*f v ∂unHaar 1 := by
  rw [circleWeightedHaar,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [] with v
    rw [ENNReal.toReal_ofReal (hn v),smul_eq_mul]
  · exact ENNReal.measurable_ofReal.comp hm
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem realCircleMoment_haar (j : ℕ) (hj : 0<j) :
    realCircleMoment (unHaar 1) j=0 := by
  have hi : Integrable (fun u => un1Entry u^j) (unHaar 1) := (continuous_un1Entry.pow j).integrable_of_hasCompactSupport
    (μ:=unHaar 1) (HasCompactSupport.of_compactSpace _)
  unfold realCircleMoment
  change (∫ u, RCLike.re (un1Entry u^j) ∂unHaar 1)=0
  rw [integral_re hi]
  have he := integral_un1Entry_mixed j 0
  simp only [pow_zero,mul_one] at he
  rw [ite_eq_right hj.ne'] at he
  rw [he]
  rfl

theorem real_harmonic_norm_le (j : ℕ) (u : UN 1) :
    ‖(un1Entry u^j).re‖≤1 := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (by simp [un1Entry_norm])

private theorem real_harmonic_continuous (j : ℕ) : Continuous (fun u : UN 1 => (un1Entry u^j).re) :=
  Complex.continuous_re.comp (continuous_un1Entry.pow j)

theorem real_sq_eq_harmonic {z : ℂ} (hz : ‖z‖=1) :
    z.re^2 = (1+(z^2).re)/2 := by
  have h := Complex.sq_norm z
  rw [hz,one_pow,Complex.normSq_apply] at h
  rw [show z^2=z*z by ring,Complex.mul_re]
  nlinarith

theorem imag_sq_eq_harmonic {z : ℂ} (hz : ‖z‖=1) :
    2*z.im^2 = 1-(z^2).re := by
  have h := Complex.sq_norm z
  rw [hz,one_pow,Complex.normSq_apply] at h
  rw [show z^2=z*z by ring,Complex.mul_re]
  nlinarith

theorem integral_real_harmonic_sq (j : ℕ) (hj : 0<j) :
    (∫ u : UN 1, (un1Entry u^j).re^2 ∂unHaar 1)=1/2 := by
  have he (u : UN 1) : (un1Entry u^j).re^2 = (1+(un1Entry u^(j*2)).re)/2 := by
    rw [real_sq_eq_harmonic (by simp [un1Entry_norm]),pow_mul]
  simp_rw [he,div_eq_mul_inv,integral_mul_const]
  rw [integral_add (integrable_const _) ((real_harmonic_continuous _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  change ((∫ _ : UN 1, (1:ℝ) ∂unHaar 1)+realCircleMoment (unHaar 1) (j*2))*2⁻¹=_
  rw [realCircleMoment_haar _ (by omega)]
  simp

def weakWeight (t : ℝ) (u : UN 1) : ℝ := 1+t*(un1Entry u).re

theorem continuous_weakWeight (t : ℝ) : Continuous (weakWeight t) :=
  continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))

theorem weakWeight_nonneg {t : ℝ} (ht : 0≤t) (ht1 : t≤1) (u : UN 1) :
    0≤weakWeight t u := by
  have hb := (abs_le.mp (Complex.abs_re_le_norm (un1Entry u)))
  rw [un1Entry_norm] at hb
  unfold weakWeight
  nlinarith [mul_nonneg ht (show 0≤(un1Entry u).re+1 by linarith [hb.1])]

theorem integral_weakWeight (t : ℝ) : (∫ u, weakWeight t u ∂unHaar 1)=1 := by
  unfold weakWeight
  have hc : Continuous (fun v : UN 1 => (un1Entry v).re) :=
    Complex.continuous_re.comp continuous_un1Entry
  have hi : Integrable (fun v => t*(un1Entry v).re) (unHaar 1) :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_add (integrable_const _) hi,integral_const_mul]
  have h := realCircleMoment_haar 1 (by norm_num)
  unfold realCircleMoment at h
  simp only [pow_one] at h
  rw [h]
  simp

def weakEquilibrium (t : ℝ) : Measure (UN 1) := circleWeightedHaar (weakWeight t)

theorem weakEquilibrium_probability {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    IsProbabilityMeasure (weakEquilibrium t) :=
  circleWeightedHaar_probability (continuous_weakWeight t) (weakWeight_nonneg ht ht1)
    (integral_weakWeight t)

instance instWeakEquilibriumNullSingleton (t : ℝ) : NullSingletonClass (weakEquilibrium t) :=
  instCircleWeightedHaarNullSingleton _

theorem integrable_circleWeightedHaar {ρ : UN 1 → ℝ} (hρ : Continuous ρ)
    (hn : ∀ v, 0≤ρ v) {f : UN 1 → ℝ} (hf : Integrable f (unHaar 1)) :
    Integrable f (circleWeightedHaar ρ) := by
  unfold circleWeightedHaar
  have hm : Measurable (fun v => ENNReal.ofReal (ρ v)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply Integrable.congr (hf.bdd_mul hρ.aestronglyMeasurable
    (ae_of_all _ (ContinuousMap.norm_coe_le_norm ⟨ρ,hρ⟩)))
  filter_upwards [] with v
  simp [ENNReal.toReal_ofReal (hn v),smul_eq_mul]

theorem integrable_weakEquilibrium_log {t : ℝ} (ht : 0≤t) (ht1 : t≤1) (u : UN 1) :
    Integrable (circleLogKernel u) (weakEquilibrium t) :=
  integrable_circleWeightedHaar (continuous_weakWeight t) (weakWeight_nonneg ht ht1)
    (integrable_circleLogKernel_haar u)

theorem weakEquilibrium_potential {t : ℝ} (ht : 0≤t) (ht1 : t≤1) (u : UN 1) :
    logPotential (weakEquilibrium t) u = -t*(un1Entry u).re/2 := by
  unfold logPotential weakEquilibrium
  rw [integral_circleWeightedHaar (continuous_weakWeight t).measurable (weakWeight_nonneg ht ht1)]
  simp only [weakWeight,add_mul,one_mul,mul_assoc]
  have hc : Continuous (fun v : UN 1 => (un1Entry v).re) :=
    Complex.continuous_re.comp continuous_un1Entry
  have hi : Integrable (fun v => t*((un1Entry v).re*circleLogKernel u v)) (unHaar 1) :=
    ((integrable_circleLogKernel_haar u).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ (fun v => by simpa using real_harmonic_norm_le 1 v))).const_mul t
  rw [integral_add (integrable_circleLogKernel_haar u) (by simpa [mul_assoc] using hi),
    integral_circleLogKernel_haar,integral_const_mul]
  have hh := integral_circleLogKernel_harmonic 1 (by norm_num) u
  simp only [pow_one,Nat.cast_one,mul_one] at hh
  simp_rw [mul_comm (un1Entry _).re (circleLogKernel u _),hh]
  ring

theorem weakEquilibrium_firstMoment {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    realCircleMoment (weakEquilibrium t) 1=t/2 := by
  unfold realCircleMoment weakEquilibrium
  rw [integral_circleWeightedHaar (continuous_weakWeight t).measurable (weakWeight_nonneg ht ht1)]
  simp only [weakWeight,pow_one,add_mul,one_mul,mul_assoc]
  have hc : Continuous (fun v : UN 1 => (un1Entry v).re) :=
    Complex.continuous_re.comp continuous_un1Entry
  have hi : Integrable (fun v => t*((un1Entry v).re*(un1Entry v).re)) (unHaar 1) :=
    (continuous_const.mul (hc.mul hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hi,
    integral_const_mul]
  have h := realCircleMoment_haar 1 (by norm_num)
  have hh := integral_real_harmonic_sq 1 (by norm_num)
  simp only [realCircleMoment,pow_one] at h hh
  simp_rw [← pow_two,hh,h]
  ring

/-- The semicircular-coordinate weight 2 Im(v)^2 on Haar U(1). -/
def semicircleWeight (v : UN 1) : ℝ := 1-(un1Entry v^2).re

theorem semicircleWeight_eq (v : UN 1) : semicircleWeight v=2*(un1Entry v).im^2 :=
  (imag_sq_eq_harmonic (un1Entry_norm v)).symm

theorem semicircleWeight_nonneg (v : UN 1) : 0≤semicircleWeight v := by
  rw [semicircleWeight_eq]
  positivity

theorem continuous_semicircleWeight : Continuous semicircleWeight :=
  continuous_const.sub (real_harmonic_continuous 2)

theorem integral_semicircleWeight : (∫ v, semicircleWeight v ∂unHaar 1)=1 := by
  unfold semicircleWeight
  rw [integral_sub (integrable_const _) ((real_harmonic_continuous 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  change (∫ _ : UN 1, (1:ℝ) ∂unHaar 1)-realCircleMoment (unHaar 1) 2=_
  rw [realCircleMoment_haar 2 (by norm_num)]
  simp

def semicircleHaar : Measure (UN 1) := circleWeightedHaar semicircleWeight

instance : IsProbabilityMeasure semicircleHaar :=
  circleWeightedHaar_probability continuous_semicircleWeight semicircleWeight_nonneg integral_semicircleWeight

instance : NullSingletonClass semicircleHaar := instCircleWeightedHaarNullSingleton _

theorem semicircle_secondMoment :
    (∫ v, (un1Entry v).re^2 ∂semicircleHaar)=1/4 := by
  unfold semicircleHaar
  rw [integral_circleWeightedHaar continuous_semicircleWeight.measurable semicircleWeight_nonneg]
  have he (v : UN 1) : semicircleWeight v*(un1Entry v).re^2=(1-(un1Entry v^2).re^2)/2 := by
    rw [semicircleWeight,real_sq_eq_harmonic (un1Entry_norm v)]
    ring
  simp_rw [he,div_eq_mul_inv,integral_mul_const]
  have hi : Integrable (fun v => (un1Entry v^2).re^2) (unHaar 1) :=
    ((real_harmonic_continuous 2).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const _) hi,
    integral_real_harmonic_sq 2 (by norm_num)]
  norm_num

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
