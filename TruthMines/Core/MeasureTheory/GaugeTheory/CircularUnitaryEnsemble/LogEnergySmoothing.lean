/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenWeights
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoFejerApproximation
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoLimit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Fejér smoothing of equilibrium measures

Smooth an arbitrary circle probability by the genuine nonnegative
Fejér kernel. Continuous tests and continuous log potentials converge
uniformly where appropriate; the smoothed probabilities have bounded
densities with respect to normalized Haar.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

/-- The peak-function theorem in the Banach space of continuous tests
gives uniform convergence over the second compact circle variable. -/
theorem fejer_average_uniform {T : UN 1 → UN 1 → ℝ} (hT : Continuous (Function.uncurry T)) :
    TendstoUniformly (fun m u => ∫ z, fejerKernel m z*T z u ∂unHaar 1) (T 1) atTop := by
  let F : UN 1 → C(UN 1,ℝ) := fun z =>
    ⟨T z,hT.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ hT
  have ht := tendsto_integral_peak_smul_of_integrable_of_tendsto
    (μ:=unHaar 1) (t:=Set.univ) (φ:=fejerKernel) (x₀:=1)
    MeasurableSet.univ (by simp) (by simp)
    (Eventually.of_forall fejerKernel_nonneg)
    fejerKernel_tendstoUniformlyOn
    (by simp_rw [Measure.restrict_univ,integral_fejerKernel]; exact tendsto_const_nhds)
    (Eventually.of_forall fun m => (continuous_fejerKernel m).aestronglyMeasurable)
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF.continuousAt
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with m hm u
  have hi : Integrable (fun z => fejerKernel m z • F z) (unHaar 1) :=
    ((continuous_fejerKernel m).smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb := ContinuousMap.norm_coe_le_norm ((∫ z, fejerKernel m z • F z ∂unHaar 1)-F 1) u
  rw [ContinuousMap.sub_apply,ContinuousMap.integral_apply hi] at hb
  simp only [ContinuousMap.smul_apply,smul_eq_mul,F] at hb
  rw [dist_comm,dist_eq_norm]
  exact hb.trans_lt hm

private theorem uniform_integral_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {ε : ℝ} (he : ∀ x, ‖f x-g x‖≤ε) :
    ‖(∫ x, f x ∂μ)-(∫ x, g x ∂μ)‖≤ε := by
  rw [← integral_sub hf hg]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ he)

private theorem integral_tendsto_uniformly {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [CompactSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {F : ℕ → α → ℝ} {f : α → ℝ} (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (ht : TendstoUniformly F f atTop) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at ht
  filter_upwards [ht (ε/2) (by linarith)] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (uniform_integral_error μ
    ((hF n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (ε:=ε/2) _)
    (by linarith)
  intro x
  exact (by simpa only [dist_comm (f x) (F n x),dist_eq_norm] using (hn x).le)

def smoothCircleWeight (ν : Measure (UN 1)) (m : ℕ) (u : UN 1) : ℝ :=
  ∫ v, fejerKernel m (u*v⁻¹) ∂ν

theorem continuous_smoothCircleWeight (ν : Measure (UN 1)) [IsFiniteMeasure ν] (m : ℕ) :
    Continuous (smoothCircleWeight ν m) := by
  unfold smoothCircleWeight
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=ν) (s:=Set.univ)
      (f:=fun u v => fejerKernel m (u*v⁻¹))
      ((continuous_fejerKernel m).comp (continuous_fst.mul (continuous_inv.comp continuous_snd)))
        isCompact_univ)

theorem smoothCircleWeight_nonneg (ν : Measure (UN 1)) (m : ℕ) (u : UN 1) :
    0≤smoothCircleWeight ν m u := integral_nonneg (fun _ => fejerKernel_nonneg _ _)

theorem integral_smoothCircleWeight (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m : ℕ) :
    (∫ u, smoothCircleWeight ν m u ∂unHaar 1)=1 := by
  unfold smoothCircleWeight
  have hc : Continuous (fun p : UN 1 × UN 1 => fejerKernel m (p.1*p.2⁻¹)) :=
    (continuous_fejerKernel m).comp (continuous_fst.mul (continuous_inv.comp continuous_snd))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_mul_right_eq_self (fejerKernel m),integral_fejerKernel]
  simp

def smoothCircle (ν : Measure (UN 1)) (m : ℕ) : Measure (UN 1) :=
  circleWeightedHaar (smoothCircleWeight ν m)

instance instSmoothCircleProbability (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (smoothCircle ν m) :=
  circleWeightedHaar_probability (continuous_smoothCircleWeight ν m) (smoothCircleWeight_nonneg ν m)
    (integral_smoothCircleWeight ν m)

instance instSmoothCircleNullSingleton (ν : Measure (UN 1)) (m : ℕ) :
    NullSingletonClass (smoothCircle ν m) := instCircleWeightedHaarNullSingleton _

theorem integrable_smoothCircle_log (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m : ℕ) (u : UN 1) :
    Integrable (circleLogKernel u) (smoothCircle ν m) :=
  integrable_circleWeightedHaar (continuous_smoothCircleWeight ν m) (smoothCircleWeight_nonneg ν m)
    (integrable_circleLogKernel_haar u)

/-- For each continuous test, the smoothed probability integrates its
true circular Fejér convolution against the original probability. -/
theorem integral_smoothCircle (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m : ℕ)
    {f : UN 1 → ℝ} (hf : Continuous f) :
    (∫ u, f u ∂smoothCircle ν m)=∫ v, fejerApprox m f v ∂ν := by
  unfold smoothCircle
  rw [integral_circleWeightedHaar (continuous_smoothCircleWeight ν m).measurable
    (smoothCircleWeight_nonneg ν m)]
  simp_rw [smoothCircleWeight,← integral_mul_const]
  have hc : Continuous (fun p : UN 1 × UN 1 => fejerKernel m (p.1*p.2⁻¹)*f p.1) :=
    ((continuous_fejerKernel m).comp (continuous_fst.mul (continuous_inv.comp continuous_snd))).mul
      (hf.comp continuous_fst)
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rfl

theorem smoothCircle_tendsto (ν : Measure (UN 1)) [IsProbabilityMeasure ν] {f : UN 1 → ℝ}
    (hf : Continuous f) :
    Tendsto (fun m => ∫ u, f u ∂smoothCircle ν m) atTop (𝓝 (∫ u, f u ∂ν)) := by
  simp_rw [integral_smoothCircle ν _ hf]
  apply integral_tendsto_uniformly ν
    (fun m => continuous_fejerApprox m f (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))) hf
  have h := fejer_average_uniform (T:=fun z u => f (z*u)) (hf.comp (continuous_fst.mul continuous_snd))
  rw [show (fun m => fejerApprox m f) = fun m u =>
      ∫ z, fejerKernel m z*f (z*u) ∂unHaar 1 by funext m u; exact fejerApprox_translation m f u]
  simpa only [one_mul] using h

private theorem un1Entry_inv_local (u : UN 1) : un1Entry u⁻¹=(un1Entry u)⁻¹ := by
  have h := congrArg un1Entry (inv_mul_cancel u)
  rw [un1Entry_mul,show un1Entry (1:UN 1)=1 by simp [un1Entry]] at h
  exact (mul_eq_one_iff_inv_eq₀ (un1Entry_ne_zero u)).mp (by rwa [mul_comm] at h) |>.symm

theorem regularLogKernel_translate (r : ℝ) (u z v : UN 1) :
    regularLogKernel r u (z*v) = regularLogKernel r (z⁻¹*u) v := by
  unfold regularLogKernel
  rw [un1Entry_mul,un1Entry_mul,un1Entry_inv_local,← un1Entry_star,star_mul]
  congr 2
  ring

theorem correctedLogKernel_translate (n : ℕ) (u z v : UN 1) :
    correctedLogKernel n u (z*v)=correctedLogKernel n (z⁻¹*u) v := by
  simp only [correctedLogKernel,regularLogKernel_translate]

theorem correctedPotential_smooth (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (m n : ℕ) (u : UN 1) :
    correctedPotential (smoothCircle ν m) n u =
      ∫ z, fejerKernel m z*correctedPotential ν n (z⁻¹*u) ∂unHaar 1 := by
  unfold correctedPotential
  have hc : Continuous (correctedLogKernel n u) :=
    (continuous_correctedLogKernel n).comp (continuous_const.prodMk continuous_id)
  rw [integral_smoothCircle ν m hc]
  simp_rw [fejerApprox_translation]
  have hcc : Continuous (fun p : UN 1 × UN 1 => fejerKernel m p.2*correctedLogKernel n u (p.2*p.1)) :=
    ((continuous_fejerKernel m).comp continuous_snd).mul (hc.comp (continuous_snd.mul continuous_fst))
  rw [integral_integral_swap (hcc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_const_mul,correctedLogKernel_translate]

theorem logPotential_smooth (ν : Measure (UN 1)) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν)) (m : ℕ) (u : UN 1) :
    logPotential (smoothCircle ν m) u =
      ∫ z, fejerKernel m z*logPotential ν (z⁻¹*u) ∂unHaar 1 := by
  have h := integral_correctedLogKernel_tendsto (smoothCircle ν m) u
    (integrable_smoothCircle_log ν m u) (f:=fun _ => 1) continuous_const (by simp)
  simp_rw [mul_one] at h
  change Tendsto (fun n => correctedPotential (smoothCircle ν m) n u) atTop
    (𝓝 (logPotential (smoothCircle ν m) u)) at h
  simp_rw [correctedPotential_smooth] at h
  have hU : TendstoUniformly (correctedPotential ν) (logPotential ν) atTop :=
    correctedPotential_tendstoUniformly ν hi hc
  have hs : TendstoUniformly (fun n z => correctedPotential ν n (z⁻¹*u))
      (fun z => logPotential ν (z⁻¹*u)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with n hn z using hn (z⁻¹*u)
  have ht := integral_tendsto_uniformly (fejerMeasure m)
    (fun n => (continuous_correctedPotential ν n).comp (continuous_inv.mul continuous_const))
    (hc.comp (continuous_inv.mul continuous_const)) hs
  simp_rw [integral_fejerMeasure] at ht
  exact tendsto_nhds_unique h ht

theorem continuous_logPotential_smooth (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) (m : ℕ) :
    Continuous (logPotential (smoothCircle ν m)) := by
  rw [show logPotential (smoothCircle ν m) = fun u =>
      ∫ z, fejerKernel m z*logPotential ν (z⁻¹*u) ∂unHaar 1 by
        funext u; exact logPotential_smooth ν hi hc m u]
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=unHaar 1) (s:=Set.univ)
      (((continuous_fejerKernel m).comp continuous_snd).mul
        (hc.comp ((continuous_inv.comp continuous_snd).mul continuous_fst))) isCompact_univ)

theorem logPotential_smooth_uniform (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) :
    TendstoUniformly (fun m => logPotential (smoothCircle ν m)) (logPotential ν) atTop := by
  have h := fejer_average_uniform (T:=fun z u => logPotential ν (z⁻¹*u))
    (hc.comp ((continuous_inv.comp continuous_fst).mul continuous_snd))
  rw [show (fun m => logPotential (smoothCircle ν m)) =
      fun m u => ∫ z, fejerKernel m z*logPotential ν (z⁻¹*u) ∂unHaar 1 by
        funext m u; exact logPotential_smooth ν hi hc m u]
  simpa only [inv_one,one_mul] using h

theorem logEnergy_smooth_tendsto (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) :
    Tendsto (fun m => ∫ u, logPotential (smoothCircle ν m) u ∂smoothCircle ν m) atTop
      (𝓝 (∫ u, logPotential ν u ∂ν)) := by
  have hu := logPotential_smooth_uniform ν hi hc
  have htest := smoothCircle_tendsto ν hc
  rw [Metric.tendstoUniformly_iff] at hu
  rw [Metric.tendsto_nhds] at htest ⊢
  intro ε hε
  filter_upwards [hu (ε/3) (by linarith),htest (ε/3) (by linarith)] with m hm hj
  have h := uniform_integral_error (smoothCircle ν m)
    ((continuous_logPotential_smooth ν hi hc m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ε:=ε/3)
    (fun u => by simpa only [dist_comm (logPotential ν u) (logPotential (smoothCircle ν m) u),dist_eq_norm] using (hm u).le)
  apply (dist_triangle _ (∫ u, logPotential ν u ∂smoothCircle ν m) _).trans_lt
  simp only [dist_eq_norm] at hj ⊢
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
