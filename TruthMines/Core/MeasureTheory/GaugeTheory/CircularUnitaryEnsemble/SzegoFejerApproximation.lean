/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoFejer
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fejér approximation in L1

Nonnegative normalized kernel averaging is an L1 contraction. The
native peak-function theorem gives pointwise convergence for continuous
functions, then density in L1 gives convergence for all integrable
symbols. In particular an almost-everywhere convergent subsequence is
available without any pointwise regularity assumption on the log symbol.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

private theorem integrable_kernel_translate (m : ℕ) (x : UN 1) {L : UN 1 → ℝ}
    (hL : Integrable L (unHaar 1)) :
    Integrable (fun y => fejerKernel m (y*x⁻¹)*L y) (unHaar 1) := by
  let f : C(UN 1,ℝ) := ⟨fun y => fejerKernel m (y*x⁻¹),
    (continuous_fejerKernel m).comp (continuous_id.mul continuous_const)⟩
  exact hL.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)

theorem fejerApprox_sub (m : ℕ) {L M : UN 1 → ℝ} (hL : Integrable L (unHaar 1))
    (hM : Integrable M (unHaar 1)) (x : UN 1) :
    fejerApprox m (L-M) x = fejerApprox m L x-fejerApprox m M x := by
  unfold fejerApprox
  simp_rw [Pi.sub_apply,mul_sub]
  exact integral_sub (integrable_kernel_translate m x hL) (integrable_kernel_translate m x hM)

set_option maxHeartbeats 1000000 in
private theorem integrable_fejer_product (m : ℕ) {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) :
    Integrable (fun p : UN 1 × UN 1 => fejerKernel m p.1 * L (p.1*p.2))
      ((unHaar 1).prod (unHaar 1)) := by
  have hms : Measurable (fun p : UN 1 × UN 1 => fejerKernel m p.1*L (p.1*p.2)) :=
    ((continuous_fejerKernel m).measurable.comp measurable_fst).mul
      (hm.comp (measurable_fst.mul measurable_snd))
  apply (integrable_prod_iff (μ:=unHaar 1) (ν:=unHaar 1) hms.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun v => ?_),?_⟩
  · change Integrable (fun x => fejerKernel m v*L (v*x)) (unHaar 1)
    have hv : Integrable (fun x => L (v*x)) (unHaar 1) :=
      (measurePreserving_mul_left (unHaar 1) v).integrable_comp_of_integrable hL
    exact hv.const_mul _
  have he (v : UN 1) : (∫ x, ‖fejerKernel m v * L (v*x)‖ ∂unHaar 1) =
      fejerKernel m v*(∫ x, ‖L x‖ ∂unHaar 1) := by
    simp_rw [norm_mul,Real.norm_of_nonneg (fejerKernel_nonneg m v),integral_const_mul]
    rw [integral_mul_left_eq_self (fun x => ‖L x‖)]
  change Integrable (fun v => ∫ x, ‖fejerKernel m v*L (v*x)‖ ∂unHaar 1) (unHaar 1)
  simp_rw [he]
  exact ((continuous_fejerKernel m).mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_fejerApprox (m : ℕ) {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) :
    logMean (fejerApprox m L)=logMean L := by
  unfold logMean
  simp_rw [fejerApprox_translation]
  rw [← integral_integral_swap (integrable_fejer_product m hm hL)]
  simp_rw [integral_const_mul,integral_mul_left_eq_self L]
  rw [integral_mul_const,integral_fejerKernel,one_mul]

theorem fejerApprox_L1_contraction (m : ℕ) {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) :
    (∫ x, ‖fejerApprox m L x‖ ∂unHaar 1) ≤ ∫ x, ‖L x‖ ∂unHaar 1 := by
  have hf := integrable_fejer_product m hm hL
  have hi : Integrable (fun x => ‖fejerApprox m L x‖) (unHaar 1) :=
    (continuous_fejerApprox m L hL).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR : Integrable (fun x => ∫ v, ‖fejerKernel m v*L (v*x)‖ ∂unHaar 1) (unHaar 1) :=
    hf.norm.integral_prod_right
  calc
    _ ≤ ∫ x, ∫ v, ‖fejerKernel m v*L (v*x)‖ ∂unHaar 1 ∂unHaar 1 := by
      apply integral_mono hi hR
      intro x
      change ‖fejerApprox m L x‖≤∫ v, ‖fejerKernel m v*L (v*x)‖ ∂unHaar 1
      rw [fejerApprox_translation]
      exact norm_integral_le_integral_norm _
    _ = _ := by
      rw [← integral_integral_swap hf.norm]
      simp_rw [norm_mul,Real.norm_of_nonneg (fejerKernel_nonneg m _),integral_const_mul,
        integral_mul_left_eq_self (fun x => ‖L x‖)]
      rw [integral_mul_const,integral_fejerKernel,one_mul]

private theorem fejerApprox_continuous_tendsto (g : BoundedContinuousFunction (UN 1) ℝ) (x : UN 1) :
    Tendsto (fun m => fejerApprox m g x) atTop (𝓝 (g x)) := by
  have hg : Continuous (fun v : UN 1 => g (v*x)) := g.continuous.comp (continuous_id.mul continuous_const)
  have hgc : Tendsto (fun v : UN 1 => g (v*x)) (𝓝 1) (𝓝 (g x)) := by
    have h' : Tendsto (fun v : UN 1 => g (v*x)) (𝓝 1) (𝓝 (g (1*x))) := hg.continuousAt
    rwa [one_mul] at h'
  have h := tendsto_integral_peak_smul_of_integrable_of_tendsto
    (μ:=unHaar 1) (t:=Set.univ) (φ:=fejerKernel) (x₀:=1)
    MeasurableSet.univ (by simp) (by simp)
    (Filter.Eventually.of_forall fejerKernel_nonneg)
    fejerKernel_tendstoUniformlyOn
    (by simp_rw [Measure.restrict_univ,integral_fejerKernel]; exact tendsto_const_nhds)
    (Filter.Eventually.of_forall fun m => (continuous_fejerKernel m).aestronglyMeasurable)
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hgc
  simpa only [fejerApprox_translation,smul_eq_mul] using h

private theorem fejerApprox_continuous_bound (g : BoundedContinuousFunction (UN 1) ℝ) (m : ℕ) (x : UN 1) :
    ‖fejerApprox m g x‖≤‖g‖ := by
  rw [fejerApprox_translation]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ v, fejerKernel m v*‖g‖ ∂unHaar 1 := by
      apply integral_mono
      · exact (((continuous_fejerKernel m).mul (g.continuous.comp (continuous_id.mul continuous_const))).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact ((continuous_fejerKernel m).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · intro v
        change ‖fejerKernel m v*g (v*x)‖≤fejerKernel m v*‖g‖
        rw [norm_mul,Real.norm_of_nonneg (fejerKernel_nonneg m v)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (v*x)) (fejerKernel_nonneg m v)
    _ = _ := by rw [integral_mul_const,integral_fejerKernel,one_mul]

private theorem fejerApprox_continuous_L1 (g : BoundedContinuousFunction (UN 1) ℝ) :
    Tendsto (fun m => ∫ x, ‖fejerApprox m g x-g x‖ ∂unHaar 1) atTop (𝓝 0) := by
  have hg : Integrable (g : UN 1→ℝ) (unHaar 1) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := tendsto_integral_of_dominated_convergence (μ:=unHaar 1)
    (F:=fun m x => ‖fejerApprox m g x-g x‖) (f:=fun _=>0)
    (fun _ => 2*‖g‖)
    (fun m => ((continuous_fejerApprox m g hg).sub g.continuous).norm.aestronglyMeasurable)
    (integrable_const _)
    (fun m => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _),two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (fejerApprox_continuous_bound g m x) (g.norm_coe_le_norm x)))
    (ae_of_all _ fun x => by
      simpa only [sub_self,norm_zero] using ((fejerApprox_continuous_tendsto g x).sub (show Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) from tendsto_const_nhds)).norm)
  simpa using h

/-- Fejér approximation in the actual real L1 distance. -/
theorem fejerApprox_L1 {L : UN 1 → ℝ} (hm : Measurable L) (hL : Integrable L (unHaar 1)) :
    Tendsto (fun m => ∫ x, ‖fejerApprox m L x-L x‖ ∂unHaar 1) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,hgi⟩ := hL.exists_boundedContinuous_integral_sub_le (ε:=ε/4) (by positivity)
  have hMg : Measurable (L-(g : UN 1→ℝ)) := hm.sub g.continuous.measurable
  have hIg : Integrable (L-(g : UN 1→ℝ)) (unHaar 1) := hL.sub hgi
  filter_upwards [(Metric.tendsto_nhds.mp (fejerApprox_continuous_L1 g)) (ε/4) (by positivity)] with m h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h ⊢
  have h1 : Integrable (fun x => ‖fejerApprox m (L-(g : UN 1→ℝ)) x‖) (unHaar 1) :=
    (continuous_fejerApprox m _ hIg).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => ‖fejerApprox m g x-g x‖) (unHaar 1) :=
    ((continuous_fejerApprox m _ hgi).sub g.continuous).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : Integrable (fun x => ‖g x-L x‖) (unHaar 1) := (hgi.sub hL).norm
  have hmain : Integrable (fun x => ‖fejerApprox m L x-L x‖) (unHaar 1) :=
    (((continuous_fejerApprox m L hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub hL).norm
  calc
    _ ≤ ∫ x, ‖fejerApprox m (L-(g : UN 1→ℝ)) x‖+‖fejerApprox m g x-g x‖+‖g x-L x‖ ∂unHaar 1 := by
      apply integral_mono hmain ((h1.add h2).add h3)
      intro x
      change ‖fejerApprox m L x-L x‖≤‖fejerApprox m (L-(g : UN 1→ℝ)) x‖+‖fejerApprox m g x-g x‖+‖g x-L x‖
      rw [fejerApprox_sub m hL hgi]
      rw [show fejerApprox m L x-L x = ((fejerApprox m L x-fejerApprox m g x)+(fejerApprox m g x-g x))+(g x-L x) by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (∫ x, ‖fejerApprox m (L-(g : UN 1→ℝ)) x‖ ∂unHaar 1) +
        (∫ x, ‖fejerApprox m g x-g x‖ ∂unHaar 1) + ∫ x, ‖g x-L x‖ ∂unHaar 1 := by
      have h12 : Integrable (fun x => ‖fejerApprox m (L-(g : UN 1→ℝ)) x‖+‖fejerApprox m g x-g x‖) (unHaar 1) := h1.add h2
      rw [integral_add h12 h3,integral_add h1 h2]
    _ < ε := by
      have hcontract := fejerApprox_L1_contraction m hMg hIg
      have hg' : (∫ x, ‖g x-L x‖ ∂unHaar 1)≤ε/4 := by simpa only [norm_sub_rev] using hg
      change (∫ x, ‖fejerApprox m (L-(g : UN 1→ℝ)) x‖ ∂unHaar 1)≤∫ x, ‖L x-g x‖ ∂unHaar 1 at hcontract
      linarith

theorem fejerApprox_ae_subsequence {L : UN 1 → ℝ} (hm : Measurable L) (hL : Integrable L (unHaar 1)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂unHaar 1,
      Tendsto (fun i => fejerApprox (n i) L x) atTop (𝓝 (L x)) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae (μ:=unHaar 1) (f:=fun m=>fejerApprox m L) (g:=L)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (fejerApprox_L1 hm hL)
  simp only [ENNReal.ofReal_zero] at h
  convert h using 1
  funext m
  have hI : Integrable (fejerApprox m L-L) (unHaar 1) :=
    ((continuous_fejerApprox m L hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub hL
  rw [eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable,← ofReal_integral_norm_eq_lintegral_enorm hI]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
